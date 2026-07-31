/*
 * ============================================================================
 * Aster Native Atomics Mapping
 * ============================================================================
 * Maps the extern "C" atomic functions declared in `core.aster`
 * (`ptr Bool`, `ptr Usize`, …) to C11 `<stdatomic.h>` intrinsics.
 *
 * Aster `Bool` lowers to C `_Bool` (Master Plan §17.1). The API therefore
 * takes `_Bool*` — matching both the Aster signatures and the generated
 * C (`MutBypass[Bool]` is a transparent `{ _Bool _inner; }` newtype).
 *
 * Inside each helper the pointer is accessed as `_Atomic(_Bool)*`. Call
 * sites must only mutate that storage through these helpers (the Mutex
 * pattern). Using `_Atomic(_Bool)` storage in the struct itself would be
 * ideal; transparent MutBypass layout keeps a plain `_Bool` for ABI
 * simplicity across TUs.
 * ============================================================================
 */

#ifndef ASTER_ATOMICS_H
#define ASTER_ATOMICS_H

#include <stddef.h>
#include <stdint.h>
#include <stdatomic.h>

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
/* Boolean (`_Bool` / Aster Bool) atomics                                       */
/* -------------------------------------------------------------------------- */

static inline _Bool aster_atomic_load_bool(const _Bool* p, int32_t order) {
    return atomic_load_explicit((_Atomic(_Bool)*)(void*)p, aster_map_order(order));
}

static inline void aster_atomic_store_bool(_Bool* p, _Bool val, int32_t order) {
    atomic_store_explicit((_Atomic(_Bool)*)(void*)p, val, aster_map_order(order));
}

static inline _Bool aster_atomic_exchange_bool(_Bool* p, _Bool val, int32_t order) {
    return atomic_exchange_explicit((_Atomic(_Bool)*)(void*)p, val, aster_map_order(order));
}

static inline _Bool aster_atomic_compare_exchange_bool(
    _Bool* p,
    _Bool* expected,
    _Bool desired,
    int32_t success_order,
    int32_t failure_order
) {
    return atomic_compare_exchange_strong_explicit(
        (_Atomic(_Bool)*)(void*)p,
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
