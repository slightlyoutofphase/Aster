/*
 * ============================================================================
 * Aster Native Atomics Mapping
 * ============================================================================
 * Maps the extern "C" atomic functions declared in `core.aster`
 * (`ptr Bool`, `ptr Usize`, …) to native atomic intrinsics.
 *
 * The header owns the entire C11 atomic surface the Aster runtime uses
 * (Master Plan §6.2.1 selects `gcc`, `clang`, or `msvc` as the host C
 * compiler, so the atomic layer must compile on all three families):
 *
 *   - GCC / Clang / MinGW: `<stdatomic.h>` is always available and is
 *     used directly.
 *   - MSVC: no supported configuration provides usable C11
 *     `<stdatomic.h>` (VS 2022 17.5+ gates it behind
 *     `/experimental:c11atomics`), so the C11 surface is emulated on
 *     top of the Win32 `Interlocked*` functions declared by
 *     `<windows.h>` (see the MSVC backend section below).
 *
 * Aster `Bool` lowers to C `uint8_t` (Master Plan §17.1: 0 = false,
 * 1 = true) — the generated prelude typedefs `aster_Bool_t` to
 * `uint8_t`, and `MutBypass[Bool]` is a transparent
 * `{ uint8_t _inner; }` newtype. The API therefore takes `uint8_t*`,
 * so generated call sites that pass `aster_Bool_t*` arguments are
 * exactly type-compatible on every supported host compiler (GCC,
 * Clang, MSVC, MinGW) with no incompatible-pointer conversions.
 *
 * Inside each helper the pointer is accessed as `_Atomic(uint8_t)*`.
 * Call sites must only mutate that storage through these helpers (the
 * Mutex pattern). Using `_Atomic(uint8_t)` storage in the struct itself
 * would be ideal; transparent MutBypass layout keeps a plain `uint8_t`
 * for ABI simplicity across TUs.
 * ============================================================================
 */

#ifndef ASTER_ATOMICS_H
#define ASTER_ATOMICS_H

#include <stddef.h>
#include <stdint.h>

#if defined(_MSC_VER)

/*
 * ----------------------------------------------------------------------------
 * MSVC backend: C11 atomic surface emulated on Win32 Interlocked functions.
 * ----------------------------------------------------------------------------
 * Every primitive below is implemented at `memory_order_seq_cst` strength:
 * the `Interlocked*` functions compile to full-barrier (`lock`-prefixed)
 * instructions on x86/x64 and to sequenced acquire/release loops on
 * ARM64, and `MemoryBarrier()` is a full hardware fence on every family.
 * C11 §7.17.3 permits an implementation to use a stronger ordering than
 * requested, so honoring every weaker `memory_order` argument with a
 * seq_cst primitive is conformant; the shim favors correctness and
 * simplicity over the weaker-order fast paths GCC/Clang emit.
 *
 * `_Atomic(T)` maps to plain `T`: the emulation guarantees object
 * atomicity only through the `atomic_*` macros below (lock-prefixed
 * read-modify-write on the containing storage), and `T`'s natural C
 * alignment keeps wide primitives (8-byte CAS on x86-64) lock-free.
 * The runtime's atomic objects are all unsigned (`bool`, `uint8_t`,
 * `uint16_t`, `uint32_t`, `uint64_t`, `size_t`), so the
 * zero-extending type promotion performed by the sizeof-dispatch
 * macros is exact for every value that flows through them.
 *
 * The 8/16-bit `Interlocked*8`/`Interlocked*16` functions require the
 * Windows 8 SDK or newer (every MSVC release that can compile the rest
 * of the runtime ships a far newer SDK).
 * ----------------------------------------------------------------------------
 */

#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>

typedef enum {
    memory_order_relaxed = 0,
    memory_order_consume = 1,
    memory_order_acquire = 2,
    memory_order_release = 3,
    memory_order_acq_rel = 4,
    memory_order_seq_cst = 5
} memory_order;

/*
 * `_Atomic(T)` collapses to `T` under MSVC: the C11 keyword is not
 * implemented by any MSVC release, and every access to an atomic
 * object in the Aster runtime goes through the `atomic_*` macros
 * defined below, which serialize via lock-prefixed primitives.
 */
#define _Atomic(T) T

/* ------------------------- 8-bit primitives ------------------------- */

static inline uint8_t aster_atomic_load_u8(volatile uint8_t* p) {
    return (uint8_t)InterlockedOr8((volatile CHAR*)p, (CHAR)0);
}

static inline void aster_atomic_store_u8(volatile uint8_t* p, uint8_t value) {
    (void)InterlockedExchange8((volatile CHAR*)p, (CHAR)value);
}

static inline uint8_t aster_atomic_exchange_u8(volatile uint8_t* p, uint8_t value) {
    return (uint8_t)InterlockedExchange8((volatile CHAR*)p, (CHAR)value);
}

static inline int aster_atomic_cas_u8(volatile uint8_t* p, uint8_t* expected, uint8_t desired) {
    const CHAR comparand = (CHAR)(*expected);
    const CHAR actual = InterlockedCompareExchange8((volatile CHAR*)p, (CHAR)desired, comparand);
    if (actual != comparand) {
        /* C11 semantics: on failure `*expected` receives the current value. */
        *expected = (uint8_t)actual;
        return 0;
    }
    return 1;
}

static inline uint8_t aster_atomic_fetch_add_u8(volatile uint8_t* p, uint8_t value) {
    return (uint8_t)InterlockedExchangeAdd8((volatile CHAR*)p, (CHAR)value);
}

static inline uint8_t aster_atomic_fetch_sub_u8(volatile uint8_t* p, uint8_t value) {
    return aster_atomic_fetch_add_u8(p, (uint8_t)(0 - value));
}

/* ------------------------- 16-bit primitives ------------------------ */

static inline uint16_t aster_atomic_load_u16(volatile uint16_t* p) {
    return (uint16_t)InterlockedOr16((volatile SHORT*)p, (SHORT)0);
}

static inline void aster_atomic_store_u16(volatile uint16_t* p, uint16_t value) {
    (void)InterlockedExchange16((volatile SHORT*)p, (SHORT)value);
}

static inline uint16_t aster_atomic_exchange_u16(volatile uint16_t* p, uint16_t value) {
    return (uint16_t)InterlockedExchange16((volatile SHORT*)p, (SHORT)value);
}

static inline int aster_atomic_cas_u16(volatile uint16_t* p, uint16_t* expected, uint16_t desired) {
    const SHORT comparand = (SHORT)(*expected);
    const SHORT actual = InterlockedCompareExchange16((volatile SHORT*)p, (SHORT)desired, comparand);
    if (actual != comparand) {
        *expected = (uint16_t)actual;
        return 0;
    }
    return 1;
}

static inline uint16_t aster_atomic_fetch_add_u16(volatile uint16_t* p, uint16_t value) {
    return (uint16_t)InterlockedExchangeAdd16((volatile SHORT*)p, (SHORT)value);
}

static inline uint16_t aster_atomic_fetch_sub_u16(volatile uint16_t* p, uint16_t value) {
    return aster_atomic_fetch_add_u16(p, (uint16_t)(0 - value));
}

/* ------------------------- 32-bit primitives ------------------------ */

static inline uint32_t aster_atomic_load_u32(volatile uint32_t* p) {
    return (uint32_t)InterlockedOr((volatile LONG*)p, (LONG)0);
}

static inline void aster_atomic_store_u32(volatile uint32_t* p, uint32_t value) {
    (void)InterlockedExchange((volatile LONG*)p, (LONG)value);
}

static inline uint32_t aster_atomic_exchange_u32(volatile uint32_t* p, uint32_t value) {
    return (uint32_t)InterlockedExchange((volatile LONG*)p, (LONG)value);
}

static inline int aster_atomic_cas_u32(volatile uint32_t* p, uint32_t* expected, uint32_t desired) {
    const LONG comparand = (LONG)(*expected);
    const LONG actual = InterlockedCompareExchange((volatile LONG*)p, (LONG)desired, comparand);
    if (actual != comparand) {
        *expected = (uint32_t)actual;
        return 0;
    }
    return 1;
}

static inline uint32_t aster_atomic_fetch_add_u32(volatile uint32_t* p, uint32_t value) {
    return (uint32_t)InterlockedExchangeAdd((volatile LONG*)p, (LONG)value);
}

static inline uint32_t aster_atomic_fetch_sub_u32(volatile uint32_t* p, uint32_t value) {
    return aster_atomic_fetch_add_u32(p, (uint32_t)(0 - value));
}

/* ------------------------- 64-bit primitives ------------------------ */

static inline uint64_t aster_atomic_load_u64(volatile uint64_t* p) {
    return (uint64_t)InterlockedOr64((volatile LONGLONG*)p, (LONGLONG)0);
}

static inline void aster_atomic_store_u64(volatile uint64_t* p, uint64_t value) {
    (void)InterlockedExchange64((volatile LONGLONG*)p, (LONGLONG)value);
}

static inline uint64_t aster_atomic_exchange_u64(volatile uint64_t* p, uint64_t value) {
    return (uint64_t)InterlockedExchange64((volatile LONGLONG*)p, (LONGLONG)value);
}

static inline int aster_atomic_cas_u64(volatile uint64_t* p, uint64_t* expected, uint64_t desired) {
    const LONGLONG comparand = (LONGLONG)(*expected);
    const LONGLONG actual = InterlockedCompareExchange64((volatile LONGLONG*)p, (LONGLONG)desired, comparand);
    if (actual != comparand) {
        *expected = (uint64_t)actual;
        return 0;
    }
    return 1;
}

static inline uint64_t aster_atomic_fetch_add_u64(volatile uint64_t* p, uint64_t value) {
    return (uint64_t)InterlockedExchangeAdd64((volatile LONGLONG*)p, (LONGLONG)value);
}

static inline uint64_t aster_atomic_fetch_sub_u64(volatile uint64_t* p, uint64_t value) {
    return aster_atomic_fetch_add_u64(p, (uint64_t)0 - value);
}

/* ------------------------------ fences ------------------------------ */

/**
 * Emulate `atomic_thread_fence`: every non-relaxed order is a full
 * hardware fence (`MemoryBarrier()` is `mfence`-equivalent on x86/x64
 * and a `dmb ish` on ARM64); a relaxed fence only needs to order
 * compiler motion, which the barrier also satisfies.
 */
static inline void aster_atomic_thread_fence(memory_order order) {
    (void)order;
    MemoryBarrier();
}

/*
 * Generic C11-surface macros: each dispatches on the object size to
 * the width-matched primitive above. The ternary chains promote every
 * result to `uint64_t`; assignment back to the object's own unsigned
 * type truncates to exactly the original width, which is value-exact
 * for the unsigned atomic objects the Aster runtime declares. The
 * `memory_order` arguments are accepted for C11 call-shape
 * compatibility and folded into the seq_cst-strength primitives
 * (conforming per C11 §7.17.3, see the backend comment above).
 */
#define atomic_load_explicit(p, order) \
    (sizeof(*(p)) == 8 ? aster_atomic_load_u64((volatile uint64_t*)(p)) : \
     sizeof(*(p)) == 4 ? aster_atomic_load_u32((volatile uint32_t*)(p)) : \
     sizeof(*(p)) == 2 ? aster_atomic_load_u16((volatile uint16_t*)(p)) : \
                         aster_atomic_load_u8((volatile uint8_t*)(p)))

#define atomic_store_explicit(p, value, order) \
    (void)(sizeof(*(p)) == 8 ? aster_atomic_store_u64((volatile uint64_t*)(p), (uint64_t)(value)) : \
           sizeof(*(p)) == 4 ? aster_atomic_store_u32((volatile uint32_t*)(p), (uint32_t)(value)) : \
           sizeof(*(p)) == 2 ? aster_atomic_store_u16((volatile uint16_t*)(p), (uint16_t)(value)) : \
                               aster_atomic_store_u8((volatile uint8_t*)(p), (uint8_t)(value)))

#define atomic_exchange_explicit(p, value, order) \
    (sizeof(*(p)) == 8 ? aster_atomic_exchange_u64((volatile uint64_t*)(p), (uint64_t)(value)) : \
     sizeof(*(p)) == 4 ? aster_atomic_exchange_u32((volatile uint32_t*)(p), (uint32_t)(value)) : \
     sizeof(*(p)) == 2 ? aster_atomic_exchange_u16((volatile uint16_t*)(p), (uint16_t)(value)) : \
                         aster_atomic_exchange_u8((volatile uint8_t*)(p), (uint8_t)(value)))

#define atomic_compare_exchange_strong_explicit(p, expected, desired, success_order, failure_order) \
    (sizeof(*(p)) == 8 ? aster_atomic_cas_u64((volatile uint64_t*)(p), (uint64_t*)(expected), (uint64_t)(desired)) : \
     sizeof(*(p)) == 4 ? aster_atomic_cas_u32((volatile uint32_t*)(p), (uint32_t*)(expected), (uint32_t)(desired)) : \
     sizeof(*(p)) == 2 ? aster_atomic_cas_u16((volatile uint16_t*)(p), (uint16_t*)(expected), (uint16_t)(desired)) : \
                         aster_atomic_cas_u8((volatile uint8_t*)(p), (uint8_t*)(expected), (uint8_t)(desired)))

#define atomic_fetch_add_explicit(p, value, order) \
    (sizeof(*(p)) == 8 ? aster_atomic_fetch_add_u64((volatile uint64_t*)(p), (uint64_t)(value)) : \
     sizeof(*(p)) == 4 ? aster_atomic_fetch_add_u32((volatile uint32_t*)(p), (uint32_t)(value)) : \
     sizeof(*(p)) == 2 ? aster_atomic_fetch_add_u16((volatile uint16_t*)(p), (uint16_t)(value)) : \
                         aster_atomic_fetch_add_u8((volatile uint8_t*)(p), (uint8_t)(value)))

#define atomic_fetch_sub_explicit(p, value, order) \
    (sizeof(*(p)) == 8 ? aster_atomic_fetch_sub_u64((volatile uint64_t*)(p), (uint64_t)(value)) : \
     sizeof(*(p)) == 4 ? aster_atomic_fetch_sub_u32((volatile uint32_t*)(p), (uint32_t)(value)) : \
     sizeof(*(p)) == 2 ? aster_atomic_fetch_sub_u16((volatile uint16_t*)(p), (uint16_t)(value)) : \
                         aster_atomic_fetch_sub_u8((volatile uint8_t*)(p), (uint8_t)(value)))

#define atomic_thread_fence(order) aster_atomic_thread_fence((order))

/*
 * Default-order forms (`memory_order_seq_cst`) used by the runtime's
 * shutdown and parking paths.
 */
#define atomic_init(p, value) ((void)(*(p) = (value)))
#define atomic_load(p) atomic_load_explicit((p), memory_order_seq_cst)
#define atomic_store(p, value) atomic_store_explicit((p), (value), memory_order_seq_cst)
#define atomic_exchange(p, value) atomic_exchange_explicit((p), (value), memory_order_seq_cst)
#define atomic_compare_exchange_strong(p, expected, desired) \
    atomic_compare_exchange_strong_explicit((p), (expected), (desired), \
                                            memory_order_seq_cst, memory_order_seq_cst)
#define atomic_fetch_add(p, value) atomic_fetch_add_explicit((p), (value), memory_order_seq_cst)
#define atomic_fetch_sub(p, value) atomic_fetch_sub_explicit((p), (value), memory_order_seq_cst)

#elif defined(__STDC_NO_ATOMICS__)

#error "Aster runtime requires C11 atomics: this toolchain defines __STDC_NO_ATOMICS__ and is not MSVC, so no atomic backend is available."

#else

#include <stdatomic.h>

#endif /* compiler-family selection */

#ifdef __cplusplus
extern "C" {
#endif

/** Map Aster's I32 MemoryOrder enum to a C11 `memory_order`. */
static inline memory_order aster_map_order(int32_t order) {
    switch (order) {
        case 0: return memory_order_relaxed;
        case 1: return memory_order_consume;
        case 2: return memory_order_acquire;
        case 3: return memory_order_release;
        case 4: return memory_order_acq_rel;
        case 5: return memory_order_seq_cst;
        default: return memory_order_seq_cst;
    }
}

/* -------------------------------------------------------------------------- */
/* Boolean (`uint8_t` / Aster Bool) atomics                                     */
/* -------------------------------------------------------------------------- */

static inline uint8_t aster_atomic_load_bool(const uint8_t* p, int32_t order) {
    return atomic_load_explicit((_Atomic(uint8_t)*)(void*)p, aster_map_order(order));
}

static inline void aster_atomic_store_bool(uint8_t* p, uint8_t val, int32_t order) {
    atomic_store_explicit((_Atomic(uint8_t)*)(void*)p, val, aster_map_order(order));
}

static inline uint8_t aster_atomic_exchange_bool(uint8_t* p, uint8_t val, int32_t order) {
    return atomic_exchange_explicit((_Atomic(uint8_t)*)(void*)p, val, aster_map_order(order));
}

static inline uint8_t aster_atomic_compare_exchange_bool(
    uint8_t* p,
    uint8_t* expected,
    uint8_t desired,
    int32_t success_order,
    int32_t failure_order
) {
    return atomic_compare_exchange_strong_explicit(
        (_Atomic(uint8_t)*)(void*)p,
        expected,
        desired,
        aster_map_order(success_order),
        aster_map_order(failure_order)
    );
}

/* -------------------------------------------------------------------------- */
/* Usize (`size_t`) atomics                                                     */
/* -------------------------------------------------------------------------- */

static inline size_t aster_atomic_load_usize(const size_t* p, int32_t order) {
    return atomic_load_explicit((_Atomic(size_t)*)(void*)p, aster_map_order(order));
}

static inline void aster_atomic_store_usize(size_t* p, size_t val, int32_t order) {
    atomic_store_explicit((_Atomic(size_t)*)(void*)p, val, aster_map_order(order));
}

static inline size_t aster_atomic_fetch_add_usize(size_t* p, size_t val, int32_t order) {
    return atomic_fetch_add_explicit((_Atomic(size_t)*)(void*)p, val, aster_map_order(order));
}

static inline size_t aster_atomic_fetch_sub_usize(size_t* p, size_t val, int32_t order) {
    return atomic_fetch_sub_explicit((_Atomic(size_t)*)(void*)p, val, aster_map_order(order));
}

#ifdef __cplusplus
}
#endif

#endif /* ASTER_ATOMICS_H */
