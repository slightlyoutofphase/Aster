/*
 * ============================================================================
 * Aster Native Work-Stealing Executor
 * ============================================================================
 * A high-performance, cross-platform, lock-free work-stealing scheduler 
 * designed for the Aster Systems Language.
 * 
 * Usage:
 *   In EXACTLY ONE source file, define ASTER_EXECUTOR_IMPL before including:
 *   
 *   #define ASTER_EXECUTOR_IMPL
 *   #include "aster_executor.h"
 * ============================================================================
 */

#ifndef ASTER_EXECUTOR_H
#define ASTER_EXECUTOR_H

#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#include <stdint.h>
#include <stdbool.h>

#ifdef __cplusplus
extern "C" {
#endif

/*
 * The C-compatible Waker definition matching the Aster standard library.
 * Passed by value to prevent Stack-Pointer UAF when the state machine yields.
 */
typedef struct aster_waker_t {
    void* task_ptr;
    void* vtable_ptr;
    bool is_detached;
    uint64_t generation;
    void (*wake_fn)(struct aster_waker_t);
} aster_waker_t;

/*
 * The C-compatible virtual method table defining the state machine.
 */
typedef struct {
    int32_t (*poll)(void* coro_ptr, aster_waker_t waker);
    void* (*get_result)(void* coro_ptr);
    void (*cancel)(void* coro_ptr);
    void (*destroy)(void* coro_ptr);
} aster_task_vtable_t;

/*
 * The fundamental entrypoint invoked by `unsafe_detach` in Aster.
 * Safely transfers ownership of a task into the native thread pool.
 */
void aster_register_detached_task(void* coro_ptr, void* vtable_ptr);

/*
 * The fundamental entrypoint invoked by `spawn` in Aster.
 * Safely enqueues a task for background execution while leaving
 * destruction responsibility to the parent `Task[T]` handle.
 */
void aster_spawn_task(void* coro_ptr, void* vtable_ptr);

/*
 * Cross-boundary Join Registry Hooks for resolving safe async synchronization 
 */
int32_t aster_poll_spawned(void* coro_ptr, aster_waker_t waker);
void aster_registry_remove(void* coro_ptr);
void aster_detach_spawned(void* coro_ptr);
void aster_cancel_spawned(void* coro_ptr);

/*
 * Explicitly initialize the executor with a specific number of threads.
 * If set to 0, it automatically scales to the system's logical CPU core count.
 * (If not called explicitly, the executor lazy-initializes on the first task).
 */
void aster_executor_init(uint32_t thread_count);

/*
 * Gracefully shuts down the executor. 
 * Cancels and destroys all pending tasks and terminates worker threads.
 */
void aster_executor_shutdown(void);

void aster_join_unwinding_spawned(void* coro_ptr);

void aster_thread_yield(void);

#ifdef __cplusplus
}
#endif

#endif // ASTER_EXECUTOR_H


/* ============================================================================
 * IMPLEMENTATION SECTION
 * ============================================================================ */

#ifdef ASTER_EXECUTOR_IMPL

#include <stdlib.h>
#include <stdio.h>
#include "aster_atomics.h" /* C11 atomic surface: <stdatomic.h> on GCC/Clang/MinGW; Win32 Interlocked emulation on MSVC. Self-contained; its guard makes the later per-TU include a no-op. */
#include <string.h>

// ----------------------------------------------------------------------------
// Fail-Fast Allocation Helpers
// ----------------------------------------------------------------------------
// The executor's control buffers (worker arrays, deques, the global queue,
// and the join registry) are existential resources: every worker dereferences
// them within one scheduling step, so a NULL return from the allocator would
// surface as an undebuggable segfault instead of a diagnostic. These helpers
// abort with a message the instant the OS refuses an allocation.

static inline void* aster_xmalloc(size_t size) {
    void* p = malloc(size);
    if (p == NULL) {
        fprintf(stderr, "aster executor: out of memory (%zu bytes)\n", size);
        abort();
    }
    return p;
}

static inline void* aster_xcalloc(size_t count, size_t size) {
    void* p = calloc(count, size);
    if (p == NULL) {
        fprintf(stderr, "aster executor: out of memory (%zu x %zu bytes)\n", count, size);
        abort();
    }
    return p;
}

// ----------------------------------------------------------------------------
// Cross-Platform Threading Abstractions
// ----------------------------------------------------------------------------
#if defined(_WIN32)
    #include <windows.h>
    #include <process.h>
    
    typedef HANDLE os_thread_t;
    typedef SRWLOCK os_mutex_t;
    typedef CONDITION_VARIABLE os_cond_t;

    #define OS_MUTEX_INIT SRWLOCK_INIT
    
    static inline void os_mutex_init(os_mutex_t* m) { InitializeSRWLock(m); }
    static inline void os_mutex_lock(os_mutex_t* m) { AcquireSRWLockExclusive(m); }
    static inline void os_mutex_unlock(os_mutex_t* m) { ReleaseSRWLockExclusive(m); }
    static inline void os_cond_init(os_cond_t* c) { InitializeConditionVariable(c); }
    static inline void os_cond_wait(os_cond_t* c, os_mutex_t* m) { SleepConditionVariableSRW(c, m, INFINITE, 0); }
    static inline void os_cond_signal(os_cond_t* c) { WakeConditionVariable(c); }
    static inline void os_cond_broadcast(os_cond_t* c) { WakeAllConditionVariable(c); }
    static inline void os_yield(void) { YieldProcessor(); }
    static inline void os_sleep_ms(uint32_t ms) { Sleep(ms); }
    
    static inline uint32_t os_get_core_count(void) {
        SYSTEM_INFO sysinfo;
        GetSystemInfo(&sysinfo);
        return sysinfo.dwNumberOfProcessors;
    }

#else
    #include <pthread.h>
    #include <unistd.h>
    #include <sched.h>
    #include <time.h>
    #include <errno.h>
    
    typedef pthread_t os_thread_t;
    typedef pthread_mutex_t os_mutex_t;
    typedef pthread_cond_t os_cond_t;

    #define OS_MUTEX_INIT PTHREAD_MUTEX_INITIALIZER

    static inline void os_mutex_init(os_mutex_t* m) { pthread_mutex_init(m, NULL); }
    static inline void os_mutex_lock(os_mutex_t* m) { pthread_mutex_lock(m); }
    static inline void os_mutex_unlock(os_mutex_t* m) { pthread_mutex_unlock(m); }
    static inline void os_cond_init(os_cond_t* c) { pthread_cond_init(c, NULL); }
    static inline void os_cond_wait(os_cond_t* c, os_mutex_t* m) { pthread_cond_wait(c, m); }
    static inline void os_cond_signal(os_cond_t* c) { pthread_cond_signal(c); }
    static inline void os_cond_broadcast(os_cond_t* c) { pthread_cond_broadcast(c); }
    static inline void os_yield(void) { sched_yield(); }
    static inline void os_sleep_ms(uint32_t ms) {
        struct timespec ts;
        ts.tv_sec = (time_t)(ms / 1000u);
        ts.tv_nsec = (long)((uint64_t)(ms % 1000u) * 1000000u);
        while (nanosleep(&ts, &ts) == -1 && errno == EINTR) {
            // Interrupted by a signal: retry with the remaining interval.
        }
    }
    
    static inline uint32_t os_get_core_count(void) {
        long cores = sysconf(_SC_NPROCESSORS_ONLN);
        return cores > 0 ? (uint32_t)cores : 4;
    }
#endif

// ----------------------------------------------------------------------------
// Thread-Local Storage Macro
// ----------------------------------------------------------------------------
#if defined(_MSC_VER) && (_MSC_VER < 1928)
    #define THREAD_LOCAL __declspec(thread)
#else
    #define THREAD_LOCAL _Thread_local
#endif

// ----------------------------------------------------------------------------
// Task Definitions
// ----------------------------------------------------------------------------
typedef struct {
    void* coro_ptr;
    aster_task_vtable_t* vtable;
    bool is_detached;
    uint64_t generation;
} aster_task_t;

#define WS_DEQUE_CAPACITY 4096 // Must be power of 2
#define GLOBAL_QUEUE_CAPACITY 65536

// ----------------------------------------------------------------------------
// Join Registry for Synchronization (High-Performance O(1) Hash Map)
// ----------------------------------------------------------------------------
typedef struct {
    void* coro_ptr;         // NULL = empty, (void*)1 = tombstone/deleted
    void* vtable_ptr;
    aster_waker_t waker;
    bool has_waker;
    bool is_done;
    bool is_detached_now;
    bool is_cancelled;
    uint64_t generation;
} join_node_t;

typedef struct {
    os_mutex_t lock;
    join_node_t* entries;
    size_t capacity;
    size_t count;          // Active count
    size_t occupied_slots; // Active + Tombstones
} join_registry_t;

static join_registry_t g_join_reg;

// MurmurHash3 64-bit integer mixer for fast O(1) dispersion
static inline size_t join_reg_hash(void* key, size_t capacity) {
    uintptr_t x = (uintptr_t)key;
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x & (capacity - 1);
}

static void join_registry_init() {
    os_mutex_init(&g_join_reg.lock);
    g_join_reg.capacity = GLOBAL_QUEUE_CAPACITY; // Must be power of 2
    g_join_reg.entries = (join_node_t*)aster_xcalloc(g_join_reg.capacity, sizeof(join_node_t));
    g_join_reg.count = 0;
    g_join_reg.occupied_slots = 0;
}

static _Atomic(uint64_t) g_next_generation = 1;

static void aster_registry_mark_spawned(void* coro_ptr, void* vtable_ptr, uint64_t gen) {
    os_mutex_lock(&g_join_reg.lock);
    
    // Sweep tombstones and resize map when occupied load factor (active + tombstones) exceeds 70%
    if (g_join_reg.occupied_slots * 10 >= g_join_reg.capacity * 7) {
        size_t old_cap = g_join_reg.capacity;
        size_t new_cap = (g_join_reg.count * 10 >= old_cap * 5) ? old_cap * 2 : old_cap;
        join_node_t* old_entries = g_join_reg.entries;
        join_node_t* new_entries = (join_node_t*)aster_xcalloc(new_cap, sizeof(join_node_t));
        
        for (size_t i = 0; i < old_cap; i++) {
            if (old_entries[i].coro_ptr != NULL && old_entries[i].coro_ptr != (void*)1) {
                size_t h = join_reg_hash(old_entries[i].coro_ptr, new_cap);
                while (new_entries[h].coro_ptr != NULL) {
                    h = (h + 1) & (new_cap - 1);
                }
                new_entries[h] = old_entries[i];
            }
        }
        g_join_reg.entries = new_entries;
        g_join_reg.capacity = new_cap;
        g_join_reg.occupied_slots = g_join_reg.count;
        free(old_entries);
    }
    
    size_t h = join_reg_hash(coro_ptr, g_join_reg.capacity);
    while (g_join_reg.entries[h].coro_ptr != NULL && g_join_reg.entries[h].coro_ptr != (void*)1) {
        h = (h + 1) & (g_join_reg.capacity - 1);
    }
    if (g_join_reg.entries[h].coro_ptr == NULL) {
        g_join_reg.occupied_slots++;
    }
    g_join_reg.entries[h].coro_ptr = coro_ptr;
    g_join_reg.entries[h].vtable_ptr = vtable_ptr;
    g_join_reg.entries[h].has_waker = false;
    g_join_reg.entries[h].is_done = false;
    g_join_reg.entries[h].is_detached_now = false;
    g_join_reg.entries[h].is_cancelled = false;
    g_join_reg.entries[h].generation = gen;
    g_join_reg.count++;
    os_mutex_unlock(&g_join_reg.lock);
}

void aster_cancel_spawned(void* coro_ptr) {
    os_mutex_lock(&g_join_reg.lock);
    size_t h = join_reg_hash(coro_ptr, g_join_reg.capacity);
    while (g_join_reg.entries[h].coro_ptr != NULL) {
        if (g_join_reg.entries[h].coro_ptr == coro_ptr) {
            g_join_reg.entries[h].is_cancelled = true;
            break;
        }
        h = (h + 1) & (g_join_reg.capacity - 1);
    }
    os_mutex_unlock(&g_join_reg.lock);
}

static bool aster_registry_check_cancelled(void* coro_ptr, uint64_t gen) {
    bool cancelled = false;
    os_mutex_lock(&g_join_reg.lock);
    size_t h = join_reg_hash(coro_ptr, g_join_reg.capacity);
    while (g_join_reg.entries[h].coro_ptr != NULL) {
        if (g_join_reg.entries[h].coro_ptr == coro_ptr && g_join_reg.entries[h].generation == gen) {
            cancelled = g_join_reg.entries[h].is_cancelled && !g_join_reg.entries[h].is_done;
            break;
        }
        h = (h + 1) & (g_join_reg.capacity - 1);
    }
    os_mutex_unlock(&g_join_reg.lock);
    return cancelled;
}

int32_t aster_poll_spawned(void* coro_ptr, aster_waker_t waker) {
    int32_t result = 1; // Pending
    os_mutex_lock(&g_join_reg.lock);
    size_t h = join_reg_hash(coro_ptr, g_join_reg.capacity);
    while (g_join_reg.entries[h].coro_ptr != NULL) {
        if (g_join_reg.entries[h].coro_ptr == coro_ptr) {
            if (g_join_reg.entries[h].is_done) {
                result = 0; // Ready
                g_join_reg.entries[h].coro_ptr = (void*)1; // Set tombstone
                g_join_reg.count--;
            } else {
                g_join_reg.entries[h].waker = waker;
                g_join_reg.entries[h].has_waker = true;
            }
            break;
        }
        h = (h + 1) & (g_join_reg.capacity - 1);
    }
    os_mutex_unlock(&g_join_reg.lock);
    return result;
}

void aster_registry_remove(void* coro_ptr) {
    os_mutex_lock(&g_join_reg.lock);
    size_t h = join_reg_hash(coro_ptr, g_join_reg.capacity);
    while (g_join_reg.entries[h].coro_ptr != NULL) {
        if (g_join_reg.entries[h].coro_ptr == coro_ptr) {
            g_join_reg.entries[h].coro_ptr = (void*)1; // Set tombstone
            g_join_reg.count--;
            break;
        }
        h = (h + 1) & (g_join_reg.capacity - 1);
    }
    os_mutex_unlock(&g_join_reg.lock);
}

void aster_detach_spawned(void* coro_ptr) {
    aster_task_vtable_t* vt_to_destroy = NULL;
    os_mutex_lock(&g_join_reg.lock);
    size_t h = join_reg_hash(coro_ptr, g_join_reg.capacity);
    while (g_join_reg.entries[h].coro_ptr != NULL) {
        if (g_join_reg.entries[h].coro_ptr == coro_ptr) {
            g_join_reg.entries[h].is_detached_now = true;
            if (g_join_reg.entries[h].is_done) {
                vt_to_destroy = (aster_task_vtable_t*)g_join_reg.entries[h].vtable_ptr;
                g_join_reg.entries[h].coro_ptr = (void*)1; // Set tombstone
                g_join_reg.count--;
            }
            break;
        }
        h = (h + 1) & (g_join_reg.capacity - 1);
    }
    os_mutex_unlock(&g_join_reg.lock);
    
    if (vt_to_destroy) {
        vt_to_destroy->destroy(coro_ptr);
    }
}

void aster_join_unwinding_spawned(void* coro_ptr) {
    while (true) {
        bool exists = false;
        os_mutex_lock(&g_join_reg.lock);
        size_t h = join_reg_hash(coro_ptr, g_join_reg.capacity);
        while (g_join_reg.entries[h].coro_ptr != NULL) {
            if (g_join_reg.entries[h].coro_ptr == coro_ptr) {
                exists = true;
                break;
            }
            h = (h + 1) & (g_join_reg.capacity - 1);
        }
        os_mutex_unlock(&g_join_reg.lock);
        
        if (!exists) {
            break;
        }
        /* Spec S17.9: block by spinning with yield backoff until the
         * executor confirms the target state machine is fully unwound
         * and destroyed. A timed sleep only throttles the check; the
         * mandated backoff is a cooperative yield. */
        os_yield();
    }
}

// ----------------------------------------------------------------------------
// Chase-Lev Lock-Free Work-Stealing Deque
// ----------------------------------------------------------------------------
#if defined(_MSC_VER)
    #define CACHE_ALIGN __declspec(align(64))
#else
    #define CACHE_ALIGN __attribute__((aligned(64)))
#endif

typedef struct CACHE_ALIGN {
    _Atomic(size_t) top;
    _Atomic(size_t) bottom;
    aster_task_t* buffer; // Non-atomic array synchronized via top/bottom barriers
    size_t mask;
} ws_deque_t;

static void ws_deque_init(ws_deque_t* q, size_t capacity) {
    atomic_init(&q->top, 0);
    atomic_init(&q->bottom, 0);
    q->mask = capacity - 1;
    q->buffer = (aster_task_t*)aster_xcalloc(capacity, sizeof(aster_task_t));
}

static bool ws_deque_push(ws_deque_t* q, aster_task_t task) {
    size_t b = atomic_load_explicit(&q->bottom, memory_order_relaxed);
    size_t t = atomic_load_explicit(&q->top, memory_order_acquire);
    
    if (b - t >= q->mask) {
        return false; // Queue full
    }
    
    q->buffer[b & q->mask] = task;
    atomic_thread_fence(memory_order_release);
    atomic_store_explicit(&q->bottom, b + 1, memory_order_relaxed);
    return true;
}

static bool ws_deque_take(ws_deque_t* q, aster_task_t* out_task) {
    size_t b = atomic_load_explicit(&q->bottom, memory_order_relaxed);
    size_t t = atomic_load_explicit(&q->top, memory_order_acquire);
    
    if (t >= b) {
        return false;
    }
    
    b = b - 1;
    atomic_store_explicit(&q->bottom, b, memory_order_relaxed);
    atomic_thread_fence(memory_order_seq_cst); // Prevent reordering with concurrent steals
    
    t = atomic_load_explicit(&q->top, memory_order_relaxed);
    
    if (t <= b) {
        *out_task = q->buffer[b & q->mask];
        if (t == b) { // Compete with concurrent stealers for the final element
            if (!atomic_compare_exchange_strong_explicit(
                    &q->top, &t, t + 1, memory_order_seq_cst, memory_order_relaxed)) {
                // Stealer won the race
                atomic_store_explicit(&q->bottom, b + 1, memory_order_relaxed);
                return false;
            }
            atomic_store_explicit(&q->bottom, b + 1, memory_order_relaxed);
        }
        return true;
    } else {
        atomic_store_explicit(&q->bottom, b + 1, memory_order_relaxed);
        return false;
    }
}

static bool ws_deque_steal(ws_deque_t* q, aster_task_t* out_task) {
    size_t t = atomic_load_explicit(&q->top, memory_order_acquire);
    atomic_thread_fence(memory_order_seq_cst);
    size_t b = atomic_load_explicit(&q->bottom, memory_order_acquire);
    
    if (t < b) {
        aster_task_t task = q->buffer[t & q->mask];
        if (atomic_compare_exchange_strong_explicit(
                &q->top, &t, t + 1, memory_order_seq_cst, memory_order_relaxed)) {
            *out_task = task;
            return true;
        }
    }
    return false;
}

static void ws_deque_destroy(ws_deque_t* q) {
    free((void*)q->buffer);
}

// ----------------------------------------------------------------------------
// Global MP-MC Injection Queue
// ----------------------------------------------------------------------------
typedef struct {
    os_mutex_t lock;
    aster_task_t* buffer;
    size_t capacity;
    size_t head;
    size_t tail;
    size_t count;
} global_queue_t;

static global_queue_t g_queue;
static os_cond_t g_queue_not_full_cond;

static void global_queue_init(size_t capacity) {
    os_mutex_init(&g_queue.lock);
    os_cond_init(&g_queue_not_full_cond);
    g_queue.capacity = capacity;
    g_queue.buffer = (aster_task_t*)aster_xcalloc(capacity, sizeof(aster_task_t));
    g_queue.head = 0;
    g_queue.tail = 0;
    g_queue.count = 0;
}

static bool global_queue_pop(aster_task_t* out_task) {
    bool success = false;
    os_mutex_lock(&g_queue.lock);
    if (g_queue.count > 0) {
        *out_task = g_queue.buffer[g_queue.head];
        g_queue.head = (g_queue.head + 1) % g_queue.capacity;
        g_queue.count--;
        success = true;
        os_cond_signal(&g_queue_not_full_cond);
    }
    os_mutex_unlock(&g_queue.lock);
    return success;
}

// ----------------------------------------------------------------------------
// Executor State & Synchronization
// ----------------------------------------------------------------------------
static uint32_t g_num_workers = 0;
static ws_deque_t* g_worker_deques = NULL;
static os_thread_t* g_worker_threads = NULL;

static _Atomic(bool) g_shutdown = false;
static _Atomic(uint32_t) g_parked_threads = 0;

static os_mutex_t g_park_mutex = OS_MUTEX_INIT;
static os_cond_t g_park_cond;

static THREAD_LOCAL int32_t t_worker_id = -1;

// ----------------------------------------------------------------------------
// Task Wakeup & Queue Injection Helper
// ----------------------------------------------------------------------------
static void aster_wake_task(aster_waker_t waker);

void aster_thread_yield(void) {
    os_yield();
}

static void aster_handle_completed_task(aster_task_t* task) {
    if (task->is_detached) {
        // Safely remove the detached task from the registry first
        os_mutex_lock(&g_join_reg.lock);
        size_t h = join_reg_hash(task->coro_ptr, g_join_reg.capacity);
        while (g_join_reg.entries[h].coro_ptr != NULL) {
            if (g_join_reg.entries[h].coro_ptr == task->coro_ptr) {
                g_join_reg.entries[h].coro_ptr = (void*)1; // Set tombstone
                g_join_reg.count--;
                break;
            }
            h = (h + 1) & (g_join_reg.capacity - 1);
        }
        os_mutex_unlock(&g_join_reg.lock);

        task->vtable->destroy(task->coro_ptr);
    } else {
        bool should_destroy = false;
        aster_waker_t waker_to_call;
        bool should_wake = false;
        
        os_mutex_lock(&g_join_reg.lock);
        size_t h = join_reg_hash(task->coro_ptr, g_join_reg.capacity);
        while (g_join_reg.entries[h].coro_ptr != NULL) {
            if (g_join_reg.entries[h].coro_ptr == task->coro_ptr) {
                if (g_join_reg.entries[h].is_detached_now) {
                    should_destroy = true;
                    g_join_reg.entries[h].coro_ptr = (void*)1; // Set tombstone
                    g_join_reg.count--;
                } else {
                    g_join_reg.entries[h].is_done = true;
                    if (g_join_reg.entries[h].has_waker) {
                        waker_to_call = g_join_reg.entries[h].waker;
                        should_wake = true;
                        g_join_reg.entries[h].has_waker = false;
                    }
                }
                break;
            }
            h = (h + 1) & (g_join_reg.capacity - 1);
        }
        os_mutex_unlock(&g_join_reg.lock);

        if (should_destroy) {
            task->vtable->destroy(task->coro_ptr);
        } else if (should_wake && waker_to_call.wake_fn) {
            waker_to_call.wake_fn(waker_to_call);
        }
    }
}

static void dummy_wake_fn(aster_waker_t waker) {
    (void)waker;
}

/*
 * Revalidate a task freshly popped from any queue before its state machine
 * is driven.
 *
 * Wakers validate liveness at wake time, but validation and queue insertion
 * are not atomic with task completion: a spawned task's registry entry
 * survives completion (with `is_done` set) until the owning parent polls the
 * join handle, and the parent destroys the coroutine afterwards. A waker
 * firing inside that window enqueues an already-completed task, so a queue
 * copy can be popped after its owner destroyed it. Every pop site therefore
 * revalidates (coro_ptr, generation) under the registry lock and accepts
 * only entries that are present and not yet done. Dropping a stale copy is
 * ownership-safe: destruction belongs to the completer or parent that
 * tombstoned the entry, never to the stale popper, and the fire-once waker
 * discipline (a stored waker is consumed when fired) keeps at most one live
 * queue copy per task generation.
 *
 * @returns true iff the caller may drive the popped coroutine.
 */
static bool aster_revalidate_popped_task(const aster_task_t* task) {
    bool live = false;
    os_mutex_lock(&g_join_reg.lock);
    size_t h = join_reg_hash(task->coro_ptr, g_join_reg.capacity);
    while (g_join_reg.entries[h].coro_ptr != NULL) {
        if (g_join_reg.entries[h].coro_ptr == task->coro_ptr &&
            g_join_reg.entries[h].generation == task->generation) {
            live = !g_join_reg.entries[h].is_done;
            break;
        }
        h = (h + 1) & (g_join_reg.capacity - 1);
    }
    os_mutex_unlock(&g_join_reg.lock);
    return live;
}

/*
 * Tear down a popped task whose cancellation was recorded in the registry.
 *
 * `cancel` starts the unwinding state machine but must never be followed
 * directly by task completion handling: the coroutine is only handed to
 * `aster_handle_completed_task` after its poll has been driven to completion
 * (result tag 0), exactly as on the normal completion path. Both cancellation
 * sites (the worker pop path and the post-park pop path) route through this
 * single helper so their teardown semantics cannot diverge.
 *
 * @param task - The claimed, cancelled task to unwind and complete.
 */
static void aster_run_cancelled_task(aster_task_t* task) {
    task->vtable->cancel(task->coro_ptr);

    // Explicitly initialize waker with struct designated names
    aster_waker_t dummy_waker = {
        .task_ptr = NULL,
        .vtable_ptr = NULL,
        .is_detached = false,
        .generation = 0,
        .wake_fn = dummy_wake_fn
    };

    // Synchronously spin the unwinding state machine to completion
    while (task->vtable->poll(task->coro_ptr, dummy_waker) != 0) {
        os_yield();
    }

    aster_handle_completed_task(task);
}

static void aster_enqueue_task_internal(aster_task_t task) {
    // Fail immediately if enqueuing after/during shutdown to prevent memory corruption
    if (atomic_load_explicit(&g_shutdown, memory_order_acquire)) {
        task.vtable->destroy(task.coro_ptr);
        return;
    }

    if (t_worker_id >= 0) {
        if (ws_deque_push(&g_worker_deques[t_worker_id], task)) {
            os_mutex_lock(&g_park_mutex);
            os_cond_signal(&g_park_cond);
            os_mutex_unlock(&g_park_mutex);
            return;
        }
    }
    
    while (true) { 
        bool pushed = false;
        os_mutex_lock(&g_queue.lock);
        if (g_queue.count < g_queue.capacity) {
            g_queue.buffer[g_queue.tail] = task;
            g_queue.tail = (g_queue.tail + 1) % g_queue.capacity;
            g_queue.count++;
            pushed = true;
        }
        os_mutex_unlock(&g_queue.lock);
        if (pushed) break;

        if (t_worker_id >= 0) {
            aster_task_t local_task;
            if (ws_deque_take(&g_worker_deques[t_worker_id], &local_task)) {
                // Popping for inline execution is a pop site: the same
                // revalidation contract applies before driving the state
                // machine. A stale copy is dropped; its owner destroys it.
                if (aster_revalidate_popped_task(&local_task)) {
                    // The same cancellation contract applies: a task whose
                    // cancellation was recorded must be unwound through the
                    // cancel path, never driven as a live poll here.
                    if (aster_registry_check_cancelled(local_task.coro_ptr, local_task.generation)) {
                        aster_run_cancelled_task(&local_task);
                    } else {
                        aster_waker_t waker = { local_task.coro_ptr, (void*)local_task.vtable, local_task.is_detached, local_task.generation, aster_wake_task };
                        int32_t result_tag = local_task.vtable->poll(local_task.coro_ptr, waker);
                        if (result_tag == 0) {
                            aster_handle_completed_task(&local_task);
                        }
                    }
                }
            } else {
                os_yield();
            }
        } else {
            os_mutex_lock(&g_queue.lock);
            while (g_queue.count >= g_queue.capacity) {
                os_cond_wait(&g_queue_not_full_cond, &g_queue.lock);
            }
            g_queue.buffer[g_queue.tail] = task;
            g_queue.tail = (g_queue.tail + 1) % g_queue.capacity;
            g_queue.count++;
            os_mutex_unlock(&g_queue.lock);
            break;
        }
    }
    
    os_mutex_lock(&g_park_mutex);
    os_cond_signal(&g_park_cond);
    os_mutex_unlock(&g_park_mutex);
}

static void aster_wake_task(aster_waker_t waker) {
    if (atomic_load_explicit(&g_shutdown, memory_order_acquire)) {
        return; 
    }
    
    os_mutex_lock(&g_join_reg.lock);
    bool valid = false;
    size_t h = join_reg_hash(waker.task_ptr, g_join_reg.capacity);
    while (g_join_reg.entries[h].coro_ptr != NULL) {
        if (g_join_reg.entries[h].coro_ptr == waker.task_ptr &&
            g_join_reg.entries[h].generation == waker.generation) {
            // A completed entry (done, awaiting its parent's join poll) no
            // longer accepts wakeups: the coroutine finished and its owner
            // will destroy it, so a wake here would only produce a stale
            // queue copy for the pop sites to drop.
            valid = !g_join_reg.entries[h].is_done;
            break;
        }
        h = (h + 1) & (g_join_reg.capacity - 1);
    }
    os_mutex_unlock(&g_join_reg.lock);
    
    if (valid) {
        aster_task_t task = {
            .coro_ptr = waker.task_ptr,
            .vtable = (aster_task_vtable_t*)waker.vtable_ptr,
            .is_detached = waker.is_detached,
            .generation = waker.generation
        };
        aster_enqueue_task_internal(task);
    }
}

static void drain_tasks_round_robin(aster_task_t* tasks, size_t count) {
    bool progressed = true;
    uint32_t stuck_spins = 0;
    while (count > 0 && stuck_spins < 1000) {
        progressed = false;
        for (size_t i = 0; i < count; ) {
            // Fix: Explicitly initialize waker with struct designated names to avoid alignment shifts
            aster_waker_t waker = {
                .task_ptr = tasks[i].coro_ptr,
                .vtable_ptr = (void*)tasks[i].vtable,
                .is_detached = tasks[i].is_detached,
                .generation = tasks[i].generation,
                .wake_fn = dummy_wake_fn
            };
            if (tasks[i].vtable->poll(tasks[i].coro_ptr, waker) == 0) {
                aster_handle_completed_task(&tasks[i]);
                tasks[i] = tasks[--count];
                progressed = true;
            } else {
                i++;
            }
        }
        if (!progressed && count > 0) {
            os_yield();
            stuck_spins++;
        } else {
            stuck_spins = 0;
        }
    }
    
    // Safety cleanup: Destroy memory directly and remove keys to prevent uncompleted data leaks
    for (size_t i = 0; i < count; i++) {
        tasks[i].vtable->destroy(tasks[i].coro_ptr);
        os_mutex_lock(&g_join_reg.lock);
        size_t h = join_reg_hash(tasks[i].coro_ptr, g_join_reg.capacity);
        while (g_join_reg.entries[h].coro_ptr != NULL) {
            if (g_join_reg.entries[h].coro_ptr == tasks[i].coro_ptr) {
                g_join_reg.entries[h].coro_ptr = (void*)1; // Set tombstone
                g_join_reg.count--;
                break;
            }
            h = (h + 1) & (g_join_reg.capacity - 1);
        }
        os_mutex_unlock(&g_join_reg.lock);
    }
}

#if defined(_WIN32)
static unsigned __stdcall worker_main(void* arg) {
#else
static void* worker_main(void* arg) {
#endif
    uint32_t my_id = (uint32_t)(uintptr_t)arg;
    t_worker_id = (int32_t)my_id;
    ws_deque_t* my_deque = &g_worker_deques[my_id];
    
    uint64_t tick = 0;
    
    while (!atomic_load_explicit(&g_shutdown, memory_order_acquire)) {
        aster_task_t task;
        bool got_task = false;
        tick++;

        if (tick % 61 == 0) {
            got_task = global_queue_pop(&task);
        }

        if (!got_task) {
            /*
             * Fairness (aging) guard: ws_deque_take pops the YOUNGEST
             * task (LIFO bottom), so a self-perpetuating chain of
             * short tasks (a spin-wait loop that keeps spawning and
             * waking helper tasks) can starve older tasks queued in
             * the same deque forever - the deque never drains far
             * enough to expose them. Every other tick, when the deque
             * holds more than a couple of tasks, take from the FIFO
             * (oldest) end instead via a self-steal, which is exactly
             * ws_deque_steal against our own deque. This bounds the
             * queuing delay of every spawned task while preserving
             * LIFO locality for the common shallow-deque case.
             */
            size_t d_bottom = atomic_load_explicit(&my_deque->bottom, memory_order_relaxed);
            size_t d_top = atomic_load_explicit(&my_deque->top, memory_order_relaxed);
            if ((d_bottom - d_top) > 2 && (tick % 2) == 0) {
                got_task = ws_deque_steal(my_deque, &task);
            }
            if (!got_task) {
                got_task = ws_deque_take(my_deque, &task);
            }
        }

        if (!got_task) {
            got_task = global_queue_pop(&task);
        }

        if (!got_task) {
            for (uint32_t i = 0; i < g_num_workers; i++) {
                uint32_t target = (my_id + i + 1) % g_num_workers;
                if (ws_deque_steal(&g_worker_deques[target], &task)) {
                    got_task = true;
                    break;
                }
            }
        }

        if (got_task) {
            // Revalidate the popped copy before driving it (see the helper's
            // contract); stale copies are dropped without touching the
            // coroutine, whose destruction belongs to its owner.
            if (!aster_revalidate_popped_task(&task)) {
                continue;
            }

            // Check cancellation via thread-safe hash lookup inside the worker thread
            if (aster_registry_check_cancelled(task.coro_ptr, task.generation)) {
                aster_run_cancelled_task(&task);
                continue;
            }

            aster_waker_t waker = { task.coro_ptr, (void*)task.vtable, task.is_detached, task.generation, aster_wake_task };
            int32_t result_tag = task.vtable->poll(task.coro_ptr, waker);
            
            if (result_tag == 0) {
                aster_handle_completed_task(&task);
            }
        } else {
            os_mutex_lock(&g_park_mutex);
            /*
             * Close the shutdown race: check the flag under the same mutex
             * that protects the broadcast.  A worker that reaches this point
             * after aster_executor_shutdown has set the flag and broadcast
             * will see the flag and leave without parking, so the subsequent
             * pthread_join cannot hang.
             */
            if (atomic_load_explicit(&g_shutdown, memory_order_acquire)) {
                os_mutex_unlock(&g_park_mutex);
                /* Fall out to the while condition, which will exit. */
            } else if (!global_queue_pop(&task)) {
                atomic_fetch_add(&g_parked_threads, 1);
                os_cond_wait(&g_park_cond, &g_park_mutex);
                atomic_fetch_sub(&g_parked_threads, 1);
            } else {
                got_task = true;
            }
            os_mutex_unlock(&g_park_mutex);
            
            if (got_task) {
                // Same revalidation contract as the main pop path above.
                if (!aster_revalidate_popped_task(&task)) {
                    continue;
                }

                if (aster_registry_check_cancelled(task.coro_ptr, task.generation)) {
                    aster_run_cancelled_task(&task);
                    continue;
                }

                aster_waker_t waker = { task.coro_ptr, (void*)task.vtable, task.is_detached, task.generation, aster_wake_task };
                int32_t result_tag = task.vtable->poll(task.coro_ptr, waker);
                if (result_tag == 0) {
                    aster_handle_completed_task(&task);
                }
            }
        }
    }
    #if defined(_WIN32)
    return 0;
    #else
    return NULL;
    #endif
}

// ----------------------------------------------------------------------------
// Initialization & Entrypoints
// ----------------------------------------------------------------------------
static void do_executor_init(uint32_t thread_count) {
    if (thread_count == 0) {
        thread_count = os_get_core_count();
    }
    
    g_num_workers = thread_count;
    g_worker_deques = (ws_deque_t*)aster_xmalloc(sizeof(ws_deque_t) * g_num_workers);
    g_worker_threads = (os_thread_t*)aster_xmalloc(sizeof(os_thread_t) * g_num_workers);
    
    join_registry_init();
    global_queue_init(GLOBAL_QUEUE_CAPACITY);
    os_cond_init(&g_park_cond);

    for (uint32_t i = 0; i < g_num_workers; i++) {
        ws_deque_init(&g_worker_deques[i], WS_DEQUE_CAPACITY);
        
        #if defined(_WIN32)
            g_worker_threads[i] = (HANDLE)_beginthreadex(NULL, 0, worker_main, (void*)(uintptr_t)i, 0, NULL);
        #else
            pthread_create(&g_worker_threads[i], NULL, worker_main, (void*)(uintptr_t)i);
        #endif
    }
}

void aster_executor_init(uint32_t thread_count) {
    static _Atomic(bool) g_initialized = false;
    
    // Thread-safe double-checked lock pattern avoiding global races
    if (!atomic_load_explicit(&g_initialized, memory_order_acquire)) {
        os_mutex_lock(&g_park_mutex);
        if (!atomic_load_explicit(&g_initialized, memory_order_relaxed)) {
            do_executor_init(thread_count);
            atomic_store_explicit(&g_initialized, true, memory_order_release);
        }
        os_mutex_unlock(&g_park_mutex);
    }
}

void aster_register_detached_task(void* coro_ptr, void* vtable_ptr) {
    aster_executor_init(0);
    uint64_t gen = atomic_fetch_add_explicit(&g_next_generation, 1, memory_order_relaxed);
    aster_registry_mark_spawned(coro_ptr, vtable_ptr, gen);
    
    os_mutex_lock(&g_join_reg.lock);
    size_t h = join_reg_hash(coro_ptr, g_join_reg.capacity);
    while (g_join_reg.entries[h].coro_ptr != NULL) {
        if (g_join_reg.entries[h].coro_ptr == coro_ptr) {
            g_join_reg.entries[h].is_detached_now = true;
            break;
        }
        h = (h + 1) & (g_join_reg.capacity - 1);
    }
    os_mutex_unlock(&g_join_reg.lock);

    aster_task_t task = {
        .coro_ptr = coro_ptr,
        .vtable = (aster_task_vtable_t*)vtable_ptr,
        .is_detached = true,
        .generation = gen
    };

    aster_enqueue_task_internal(task);
}

void aster_spawn_task(void* coro_ptr, void* vtable_ptr) {
    aster_executor_init(0);
    uint64_t gen = atomic_fetch_add_explicit(&g_next_generation, 1, memory_order_relaxed);
    aster_registry_mark_spawned(coro_ptr, vtable_ptr, gen);

    aster_task_t task = {
        .coro_ptr = coro_ptr,
        .vtable = (aster_task_vtable_t*)vtable_ptr,
        .is_detached = false,
        .generation = gen
    };

    aster_enqueue_task_internal(task);
}

void aster_executor_shutdown(void) {
    /*
     * Perform the flag store under the park mutex so that it is atomic
     * with respect to the workers' decision to park.  Any worker that
     * subsequently acquires the mutex will observe the flag and will not
     * enter os_cond_wait, guaranteeing that the joins below cannot hang.
     */
    os_mutex_lock(&g_park_mutex);
    if (atomic_exchange(&g_shutdown, true) == true) {
        os_mutex_unlock(&g_park_mutex);
        return; // Already shut down
    }
    os_cond_broadcast(&g_park_cond);
    os_mutex_unlock(&g_park_mutex);
    
    os_cond_broadcast(&g_queue_not_full_cond);

    // Join all threads
    for (uint32_t i = 0; i < g_num_workers; i++) {
        #if defined(_WIN32)
            WaitForSingleObject(g_worker_threads[i], INFINITE);
            CloseHandle(g_worker_threads[i]);
        #else
            pthread_join(g_worker_threads[i], NULL);
        #endif
    }

    /*
     * Drain ownership note: the residual drain runs on the joining thread
     * by design. Workers exit as soon as they observe the shutdown flag,
     * wakes are suppressed once the flag is set (aster_wake_task), and
     * aster_poll_spawned re-checks the registry at every poll, so the
     * single-threaded bounded round-robin below is the only site that can
     * drive the unwinding state machines to completion without racing the
     * suppressed wake machinery.
     */
    aster_task_t drain_task;
    size_t temp_cap = GLOBAL_QUEUE_CAPACITY + (size_t)g_num_workers * WS_DEQUE_CAPACITY;
    aster_task_t* temp_tasks = (aster_task_t*)aster_xmalloc(sizeof(aster_task_t) * temp_cap);
    size_t count = 0;

    // Harvest tasks left in worker-local deques. Workers exit on the flag
    // without emptying their deques, and destroying the deque buffer
    // without harvesting leaked every remaining coroutine (and its join
    // registry entry). Each harvested copy takes the pop-site contracts:
    // stale copies are dropped, live ones are cancelled into the drain
    // batch exactly like global-queue tasks below.
    for (uint32_t i = 0; i < g_num_workers; i++) {
        while (ws_deque_take(&g_worker_deques[i], &drain_task)) {
            if (!aster_revalidate_popped_task(&drain_task)) {
                continue;
            }
            if (drain_task.is_detached) {
                drain_task.vtable->cancel(drain_task.coro_ptr);
            } else {
                aster_cancel_spawned(drain_task.coro_ptr);
                drain_task.vtable->cancel(drain_task.coro_ptr);
            }
            temp_tasks[count++] = drain_task;
        }
        ws_deque_destroy(&g_worker_deques[i]);
    }

    // Drain and destroy any remaining tasks in the global queue
    while (global_queue_pop(&drain_task)) {
        // Shutdown draining is single-threaded, but the pop-site revalidation
        // contract still applies: a stale copy of an already-completed task
        // must be dropped instead of driven or double-destroyed.
        if (!aster_revalidate_popped_task(&drain_task)) {
            continue;
        }
        if (drain_task.is_detached) {
            drain_task.vtable->cancel(drain_task.coro_ptr);
        } else {
            aster_cancel_spawned(drain_task.coro_ptr);
            drain_task.vtable->cancel(drain_task.coro_ptr);
        }
        temp_tasks[count++] = drain_task;
    }
    drain_tasks_round_robin(temp_tasks, count);
    free(temp_tasks);

    /*
     * Residual sweep: a task parked at an await point when shutdown was
     * signalled is reachable from no queue. Its completion wake is
     * suppressed once the flag is set (aster_wake_task), so the re-entry
     * path it was waiting for can never fire and its frame would leak
     * with its registry entry still open. Cancel and unwind each such
     * task here -- the same teardown the pop sites and the drain batch
     * use -- so its defers run, its frame is freed, and the entry is
     * closed. Entries are tombstoned up front: a late-firing waker must
     * never observe a swept (already-destroyed) coroutine as valid. The
     * batch above is fully done or tombstoned by the time the sweep
     * runs, so it only ever collects genuinely parked tasks.
     */
    os_mutex_lock(&g_join_reg.lock);
    size_t sweep_cap = g_join_reg.count > 0 ? g_join_reg.count : 1;
    aster_task_t* sweep_tasks = (aster_task_t*)aster_xmalloc(sizeof(aster_task_t) * sweep_cap);
    size_t sweep_count = 0;
    for (size_t i = 0; i < g_join_reg.capacity; i++) {
        if (g_join_reg.entries[i].coro_ptr != NULL && g_join_reg.entries[i].coro_ptr != (void*)1 &&
            !g_join_reg.entries[i].is_done) {
            sweep_tasks[sweep_count].coro_ptr = g_join_reg.entries[i].coro_ptr;
            sweep_tasks[sweep_count].vtable = (aster_task_vtable_t*)g_join_reg.entries[i].vtable_ptr;
            sweep_tasks[sweep_count].is_detached = g_join_reg.entries[i].is_detached_now;
            sweep_tasks[sweep_count].generation = g_join_reg.entries[i].generation;
            sweep_count++;
            g_join_reg.entries[i].coro_ptr = NULL;
            g_join_reg.count--;
        }
    }
    os_mutex_unlock(&g_join_reg.lock);

    for (size_t i = 0; i < sweep_count; i++) {
        sweep_tasks[i].vtable->cancel(sweep_tasks[i].coro_ptr);

        aster_waker_t sweep_waker = {
            .task_ptr = NULL,
            .vtable_ptr = NULL,
            .is_detached = false,
            .generation = 0,
            .wake_fn = dummy_wake_fn
        };
        while (sweep_tasks[i].vtable->poll(sweep_tasks[i].coro_ptr, sweep_waker) != 0) {
            os_yield();
        }
        sweep_tasks[i].vtable->destroy(sweep_tasks[i].coro_ptr);
    }
    free(sweep_tasks);

    // Completely destroy completed spawned tasks never polled/destroyed by blocked parents
    os_mutex_lock(&g_join_reg.lock);
    for (size_t i = 0; i < g_join_reg.capacity; i++) {
        if (g_join_reg.entries[i].coro_ptr != NULL && g_join_reg.entries[i].coro_ptr != (void*)1) {
            if (g_join_reg.entries[i].is_done) {
                aster_task_vtable_t* vt = (aster_task_vtable_t*)g_join_reg.entries[i].vtable_ptr;
                vt->destroy(g_join_reg.entries[i].coro_ptr);
            }
            g_join_reg.entries[i].coro_ptr = NULL;
        }
    }
    os_mutex_unlock(&g_join_reg.lock);

    // Note: g_join_reg.entries and g_join_reg.lock are deliberately NOT freed here.
    // Keeping the registry allocation active for the remaining lifespan of the process
    // ensures late-firing OS wakers query valid structures rather than causing a segfault.
    free(g_worker_deques);
    free(g_worker_threads);
    free(g_queue.buffer);
}

#endif // ASTER_EXECUTOR_IMPL