/*
 * Throwaway behavioral check for the MSVC backend of aster_atomics.h.
 *
 * Compiles the header with `_MSC_VER` forced (so the Win32 Interlocked
 * emulation branch is taken) and provides sequential stub implementations
 * of the Interlocked primitives. This validates the shim's dispatch
 * macros, expected-value write-back, truncation, and wraparound logic —
 * the atomicity itself is delegated to the real lock-prefixed winnt.h
 * primitives on Windows and cannot be exercised on a POSIX host.
 */
#include <stdio.h>
#include <stdbool.h>
#include <string.h>

#define _MSC_VER 1930
#include "aster_atomics.h"

/*
 * Sequential stub implementations for the Interlocked symbols declared by
 * the stub windows.h (non-static: they implement the extern declarations).
 */

CHAR InterlockedOr8(volatile CHAR* p, CHAR v) { CHAR o = *p; *p = (CHAR)(o | v); return o; }
SHORT InterlockedOr16(volatile SHORT* p, SHORT v) { SHORT o = *p; *p = (SHORT)(o | v); return o; }
LONG InterlockedOr(volatile LONG* p, LONG v) { LONG o = *p; *p = (LONG)(o | v); return o; }
LONGLONG InterlockedOr64(volatile LONGLONG* p, LONGLONG v) { LONGLONG o = *p; *p = (LONGLONG)(o | v); return o; }

CHAR InterlockedExchange8(volatile CHAR* p, CHAR v) { CHAR o = *p; *p = v; return o; }
SHORT InterlockedExchange16(volatile SHORT* p, SHORT v) { SHORT o = *p; *p = v; return o; }
LONG InterlockedExchange(volatile LONG* p, LONG v) { LONG o = *p; *p = v; return o; }
LONGLONG InterlockedExchange64(volatile LONGLONG* p, LONGLONG v) { LONGLONG o = *p; *p = v; return o; }

CHAR InterlockedCompareExchange8(volatile CHAR* p, CHAR x, CHAR c) { CHAR o = *p; if (o == c) *p = x; return o; }
SHORT InterlockedCompareExchange16(volatile SHORT* p, SHORT x, SHORT c) { SHORT o = *p; if (o == c) *p = x; return o; }
LONG InterlockedCompareExchange(volatile LONG* p, LONG x, LONG c) { LONG o = *p; if (o == c) *p = x; return o; }
LONGLONG InterlockedCompareExchange64(volatile LONGLONG* p, LONGLONG x, LONGLONG c) { LONGLONG o = *p; if (o == c) *p = x; return o; }

CHAR InterlockedExchangeAdd8(volatile CHAR* p, CHAR v) { CHAR o = *p; *p = (CHAR)(o + v); return o; }
SHORT InterlockedExchangeAdd16(volatile SHORT* p, SHORT v) { SHORT o = *p; *p = (SHORT)(o + v); return o; }
LONG InterlockedExchangeAdd(volatile LONG* p, LONG v) { LONG o = *p; *p = (LONG)(o + v); return o; }
LONGLONG InterlockedExchangeAdd64(volatile LONGLONG* p, LONGLONG v) { LONGLONG o = *p; *p = (LONGLONG)(o + v); return o; }

void MemoryBarrier(void) { }

static int g_failures = 0;

static void check(const char* what, int ok) {
    printf("%s %s\n", ok ? "[ok]" : "[FAIL]", what);
    if (!ok) g_failures++;
}

int main(void) {
    /* 32-bit surface. */
    static volatile uint32_t v32;
    atomic_store_explicit(&v32, 5u, memory_order_seq_cst);
    check("u32 store/load", atomic_load_explicit(&v32, memory_order_relaxed) == 5u);
    check("u32 exchange", atomic_exchange_explicit(&v32, 7u, memory_order_seq_cst) == 5u &&
                            atomic_load(&v32) == 7u);
    {
        uint32_t expected = 7u;
        check("u32 cas success", atomic_compare_exchange_strong_explicit(&v32, &expected, 9u,
                                   memory_order_seq_cst, memory_order_relaxed) == 1 &&
                                 atomic_load(&v32) == 9u && expected == 7u);
        expected = 100u;
        check("u32 cas failure write-back",
              atomic_compare_exchange_strong_explicit(&v32, &expected, 1u,
                memory_order_seq_cst, memory_order_relaxed) == 0 && expected == 9u);
    }
    check("u32 fetch_add", atomic_fetch_add_explicit(&v32, 3u, memory_order_seq_cst) == 9u &&
                             atomic_load(&v32) == 12u);
    check("u32 fetch_sub", atomic_fetch_sub_explicit(&v32, 2u, memory_order_seq_cst) == 12u &&
                             atomic_load(&v32) == 10u);
    atomic_init(&v32, 42u);
    check("atomic_init", atomic_load(&v32) == 42u);

    /* 8-bit surface incl. wraparound. */
    static volatile uint8_t v8;
    atomic_store(&v8, 0xFFu);
    check("u8 store/load", atomic_load_explicit(&v8, memory_order_relaxed) == 0xFFu);
    check("u8 fetch_add wrap", atomic_fetch_add(&v8, 1) == 0xFFu && atomic_load(&v8) == 0u);
    {
        uint8_t expected = 200u;
        check("u8 cas failure write-back",
              atomic_compare_exchange_strong(&v8, &expected, 1u) == 0 && expected == 0u);
    }

    /* 16-bit surface incl. wraparound. */
    static volatile uint16_t v16;
    atomic_store(&v16, 0u);
    check("u16 fetch_sub wrap", atomic_fetch_sub(&v16, 1u) == 0u &&
                                  atomic_load(&v16) == 0xFFFFu);

    /* 64-bit surface. */
    static volatile uint64_t v64;
    atomic_store(&v64, 0xDEADBEEFCAFEBABEull);
    check("u64 store/load", atomic_load_explicit(&v64, memory_order_relaxed) == 0xDEADBEEFCAFEBABEull);
    {
        uint64_t expected = 0xDEADBEEFCAFEBABEull;
        check("u64 cas success",
              atomic_compare_exchange_strong_explicit(&v64, &expected, 1ull,
                memory_order_seq_cst, memory_order_relaxed) == 1 && atomic_load(&v64) == 1ull);
    }

    /* Bool-shaped object (1 byte) through the executor's usage patterns. */
    static volatile bool vbool;
    atomic_init(&vbool, false);
    check("bool init", atomic_load_explicit(&vbool, memory_order_acquire) == false);
    atomic_store_explicit(&vbool, true, memory_order_release);
    check("bool store/exchange", atomic_exchange(&vbool, true) == true &&
                                   atomic_load(&vbool) == true);

    /* Chase-Lev-deque-shaped size_t CAS on struct fields. */
    typedef struct { size_t top; size_t bottom; } deque_t;
    static deque_t q;
    atomic_init(&q.top, 0);
    atomic_init(&q.bottom, 0);
    {
        size_t b = atomic_load_explicit(&q.bottom, memory_order_relaxed);
        atomic_store_explicit(&q.bottom, b + 1, memory_order_relaxed);
        size_t t = atomic_load_explicit(&q.top, memory_order_acquire);
        size_t expected = t;
        check("deque cas push shape",
              atomic_compare_exchange_strong_explicit(&q.top, &expected, t + 1,
                memory_order_seq_cst, memory_order_relaxed) == 1 &&
              atomic_load_explicit(&q.top, memory_order_relaxed) == 1);
    }

    /* Fences compile and execute. */
    atomic_thread_fence(memory_order_seq_cst);
    atomic_thread_fence(memory_order_release);
    atomic_thread_fence(memory_order_relaxed);
    check("fences execute", 1);

    if (g_failures == 0) {
        printf("ALL SHIM BEHAVIOR CHECKS PASSED\n");
        return 0;
    }
    printf("%d SHIM BEHAVIOR CHECK(S) FAILED\n", g_failures);
    return 1;
}
