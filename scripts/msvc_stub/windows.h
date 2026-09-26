/*
 * Throwaway syntax-check stub: the documented Win32 Interlocked / MemoryBarrier
 * signatures (winnt.h surface) needed to type-check the MSVC backend of
 * aster_atomics.h on a POSIX host. Declarations only — no definitions.
 */
#ifndef STUB_WINDOWS_H
#define STUB_WINDOWS_H

typedef char CHAR;
typedef short SHORT;
typedef long LONG;
typedef long long LONGLONG;

CHAR InterlockedOr8(volatile CHAR* Destination, CHAR Value);
SHORT InterlockedOr16(volatile SHORT* Destination, SHORT Value);
LONG InterlockedOr(volatile LONG* Destination, LONG Value);
LONGLONG InterlockedOr64(volatile LONGLONG* Destination, LONGLONG Value);

CHAR InterlockedExchange8(volatile CHAR* Target, CHAR Value);
SHORT InterlockedExchange16(volatile SHORT* Target, SHORT Value);
LONG InterlockedExchange(volatile LONG* Target, LONG Value);
LONGLONG InterlockedExchange64(volatile LONGLONG* Target, LONGLONG Value);

CHAR InterlockedCompareExchange8(volatile CHAR* Destination, CHAR Exchange, CHAR Comparand);
SHORT InterlockedCompareExchange16(volatile SHORT* Destination, SHORT Exchange, SHORT Comparand);
LONG InterlockedCompareExchange(volatile LONG* Destination, LONG Exchange, LONG Comparand);
LONGLONG InterlockedCompareExchange64(volatile LONGLONG* Destination, LONGLONG Exchange, LONGLONG Comparand);

CHAR InterlockedExchangeAdd8(volatile CHAR* Addend, CHAR Value);
SHORT InterlockedExchangeAdd16(volatile SHORT* Addend, SHORT Value);
LONG InterlockedExchangeAdd(volatile LONG* Addend, LONG Value);
LONGLONG InterlockedExchangeAdd64(volatile LONGLONG* Addend, LONGLONG Value);

void MemoryBarrier(void);

#endif /* STUB_WINDOWS_H */
