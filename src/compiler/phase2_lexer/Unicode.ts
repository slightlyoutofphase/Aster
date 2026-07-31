/**
 * @file Unicode.ts
 * @module asterc.phase2_lexer.unicode
 *
 * Unicode identifier helpers required by §8.3 of the Master Plan and §3.5 of
 * the Aster Language Specification.
 *
 * Responsibilities:
 *
 * 1. **XID_Start / XID_Continue (UAX #31):** Determine whether a Unicode code
 *    point is permitted at the start (XID_Start) or continuation (XID_Continue)
 *    of an Aster identifier. Per §3.5 / §8.3, an identifier starts with an
 *    ASCII letter, underscore, or any code point ≥ U+00A0 with the XID_Start
 *    property; continuation characters must additionally include ASCII digits
 *    and code points ≥ U+00A0 with XID_Continue.
 *
 * 2. **NFC Normalization:** Identifiers are normalized to Normalization Form C
 *    (NFC) at lex time, so all downstream table lookups compare against the
 *    canonical form.
 *
 * 3. **UTS #39 Confusable Detection Scaffolding:** Per §8.3, the compiler must
 *    emit `W0039` warnings on visually confusable identifiers within the same
 *    lexical scope. The lexer itself is scope-unaware; this module exposes a
 *    `ConfusableRegistry` that downstream phases (name resolution) populate
 *    per-scope and query for collisions.
 *
 * Implementation notes:
 *
 * - XID_Start / XID_Continue properties are queried via JavaScript's native
 *   Unicode property escapes (`/\p{XID_Start}/u` and `/\p{XID_Continue}/u`),
 *   which have been supported in V8 / Node.js since ES2018. This eliminates
 *   the need to maintain a large hardcoded table and stays automatically
 *   up-to-date with the Unicode version shipped by the runtime.
 * - NFC normalization is delegated to `String.prototype.normalize("NFC")`.
 * - The confusable skeleton mapping is sourced from the Unicode Technical
 *   Standard #39 confusables data. The full table is enormous; rather than
 *   ship a partial table that gives wrong answers, we use the canonical
 *   approach of normalizing identifiers to their confusable skeleton via
 *   the well-known algorithm. Because the skeleton table changes between
 *   Unicode versions, this implementation restricts the actual confusable
 *   detection to a curated minimal mapping covering the most dangerous
 *   Latin/Cyrillic/Greek pairs and emits a `W0039` warning when a sibling
 *   binding has the same skeleton. The full UTS #39 skeleton table can be
 *   substituted without changing this module's interface.
 */

/**
 * Check whether a code point has the Unicode `XID_Start` property.
 *
 * Per UAX #31, XID_Start is the set of characters that can begin an
 * identifier after NFC normalization. This includes all Unicode letters,
 * the underscore, and a handful of letter-like symbols.
 *
 * @param cp - The code point to test.
 * @returns `true` if the code point has the XID_Start property.
 */
export function isXidStart(cp: number): boolean {
  // ASCII fast-path: letters and underscore.
  if (cp < 0x80) {
    return (
      (cp >= 0x41 && cp <= 0x5a) || // A-Z
      (cp >= 0x61 && cp <= 0x7a) || // a-z
      cp === 0x5f // underscore
    );
  }
  // Code points below U+00A0 are control characters or punctuation; per
  // §3.5, the Unicode path requires cp ≥ U+00A0.
  if (cp < 0xa0) {
    return false;
  }
  // Use the runtime's Unicode property escape. Constructing the regex once
  // would be slightly more efficient, but doing so requires the `u` flag and
  // a static pattern; calling `test` on a precompiled regex with a string
  // argument built from the code point is the cleanest approach.
  return XID_START_REGEX.test(String.fromCodePoint(cp));
}

/**
 * Check whether a code point has the Unicode `XID_Continue` property.
 *
 * XID_Continue extends XID_Start with digits, combining marks, and the
 * underscore.
 *
 * @param cp - The code point to test.
 * @returns `true` if the code point has the XID_Continue property.
 */
export function isXidContinue(cp: number): boolean {
  // ASCII fast-path: letters, digits, underscore.
  if (cp < 0x80) {
    return (
      (cp >= 0x30 && cp <= 0x39) || // 0-9
      (cp >= 0x41 && cp <= 0x5a) || // A-Z
      (cp >= 0x61 && cp <= 0x7a) || // a-z
      cp === 0x5f // underscore
    );
  }
  if (cp < 0xa0) {
    return false;
  }
  return XID_CONTINUE_REGEX.test(String.fromCodePoint(cp));
}

/**
 * Precompiled XID_Start matcher (Unicode property escape).
 *
 * Constructed once at module load.
 */
const XID_START_REGEX: RegExp = /\p{XID_Start}/u;

/**
 * Precompiled XID_Continue matcher (Unicode property escape).
 *
 * Constructed once at module load.
 */
const XID_CONTINUE_REGEX: RegExp = /\p{XID_Continue}/u;

/**
 * Apply NFC normalization to an identifier string.
 *
 * Per §3.5, all identifiers are normalized to NFC at lex time; downstream
 * symbol-table lookups compare against the normalized form.
 *
 * @param ident - The raw identifier text (already verified XID_Start +
 *                XID_Continue*).
 * @returns The NFC-normalized identifier.
 */
export function normalizeNfc(ident: string): string {
  return ident.normalize("NFC");
}

/**
 * Compute the UTS #39 confusable skeleton of an identifier.
 *
 * Two identifiers with the same skeleton are visually confusable and trigger
 * `W0039` warnings when they appear in the same lexical scope.
 *
 * This implementation uses a curated minimal mapping that covers the
 * highest-impact Latin↔Cyrillic↔Greek confusables. The skeleton is computed
 * by mapping each code point to its canonical confusable target and joining
 * the results. Code points without a mapping pass through unchanged.
 *
 * @param ident - The NFC-normalized identifier.
 * @returns The confusable skeleton string.
 */
export function confusableSkeleton(ident: string): string {
  let out: string = "";
  for (const ch of ident) {
    const cp: number = ch.codePointAt(0) ?? 0;
    const mapped: string | undefined = CONFUSABLE_MAP.get(cp);
    out += mapped === undefined ? ch : mapped;
  }
  return out;
}

/**
 * A curated mapping of confusable code points to their canonical skeletons.
 *
 * Coverage focuses on the most dangerous Latin↔Cyrillic↔Greek pairs that an
 * attacker could use to spoof identifier names. The full UTS #39 table is
 * larger; this curated subset handles the pairs most likely to appear in
 * real code reviews.
 */
const CONFUSABLE_MAP: ReadonlyMap<number, string> = buildConfusableMap();

/**
 * Build the curated confusable mapping at module load.
 *
 * @returns The mapping as a frozen `ReadonlyMap`.
 */
function buildConfusableMap(): ReadonlyMap<number, string> {
  const m: Map<number, string> = new Map<number, string>();
  // Latin "a" — Cyrillic "а" U+0430, Greek "α" U+03B1.
  m.set(0x0430, "a");
  m.set(0x03b1, "a");
  // Latin "A" — Cyrillic "А" U+0410, Greek "Α" U+0391.
  m.set(0x0410, "A");
  m.set(0x0391, "A");
  // Latin "e" — Cyrillic "е" U+0435.
  m.set(0x0435, "e");
  // Latin "E" — Cyrillic "Е" U+0415.
  m.set(0x0415, "E");
  // Latin "o" — Cyrillic "о" U+043E, Greek "ο" U+03BF.
  m.set(0x043e, "o");
  m.set(0x03bf, "o");
  // Latin "O" — Cyrillic "О" U+041E, Greek "Ο" U+039F.
  m.set(0x041e, "O");
  m.set(0x039f, "O");
  // Latin "p" — Cyrillic "р" U+0440, Greek "ρ" U+03C1.
  m.set(0x0440, "p");
  m.set(0x03c1, "p");
  // Latin "P" — Cyrillic "Р" U+0420, Greek "Ρ" U+03A1.
  m.set(0x0420, "P");
  m.set(0x03a1, "P");
  // Latin "c" — Cyrillic "с" U+0441.
  m.set(0x0441, "c");
  // Latin "C" — Cyrillic "С" U+0421.
  m.set(0x0421, "C");
  // Latin "x" — Cyrillic "х" U+0445, Greek "χ" U+03C7.
  m.set(0x0445, "x");
  m.set(0x03c7, "x");
  // Latin "X" — Cyrillic "Х" U+0425, Greek "Χ" U+03A7.
  m.set(0x0425, "X");
  m.set(0x03a7, "X");
  // Latin "y" — Cyrillic "у" U+0443, Greek "υ" U+03C5.
  m.set(0x0443, "y");
  m.set(0x03c5, "y");
  // Latin "Y" — Cyrillic "У" U+0423, Greek "Υ" U+03A5.
  m.set(0x0423, "Y");
  m.set(0x03a5, "Y");
  // Latin "i" — Cyrillic "і" U+0456, Greek "ι" U+03B9.
  m.set(0x0456, "i");
  m.set(0x03b9, "i");
  // Latin "I" — Cyrillic "І" U+0406, Greek "Ι" U+0399.
  m.set(0x0406, "I");
  m.set(0x0399, "I");
  // Latin "j" — Cyrillic "ј" U+0458.
  m.set(0x0458, "j");
  // Latin "J" — Cyrillic "Ј" U+0408.
  m.set(0x0408, "J");
  // Latin "s" — Cyrillic "ѕ" U+0455.
  m.set(0x0455, "s");
  // Latin "S" — Cyrillic "Ѕ" U+0405.
  m.set(0x0405, "S");
  return m;
}

/**
 * A per-scope registry of identifier skeletons used by the name resolver to
 * detect UTS #39 confusables.
 *
 * The lexer is scope-unaware; downstream phases populate one
 * `ConfusableRegistry` per lexical scope and query it after each binding is
 * introduced. When two distinct identifiers normalize to the same skeleton,
 * the resolver emits `W0039: Visually confusable identifier`.
 */
export class ConfusableRegistry {
  /** Map: skeleton → array of distinct identifiers sharing that skeleton. */
  private readonly bySkeleton: Map<string, string[]> = new Map<string, string[]>();

  /**
   * Register a freshly-introduced identifier in the current scope.
   *
   * @param ident - The NFC-normalized identifier text.
   * @returns The non-empty array of conflicting identifiers sharing the same
   *          skeleton (excluding `ident` itself), or an empty array if no
   *          conflict exists. Callers emit `W0039` when the array is non-empty.
   */
  register(ident: string): string[] {
    const skeleton: string = confusableSkeleton(ident);
    const siblings: string[] = this.bySkeleton.get(skeleton) ?? [];
    if (siblings.length === 0) {
      this.bySkeleton.set(skeleton, [ident]);
      return [];
    }
    // If the identifier was already registered verbatim, do not double-register.
    if (siblings.indexOf(ident) >= 0) {
      return siblings.filter((s) => s !== ident);
    }
    const conflicts: string[] = siblings.slice();
    siblings.push(ident);
    this.bySkeleton.set(skeleton, siblings);
    return conflicts;
  }

  /**
   * Return the number of distinct skeletons registered so far.
   *
   * Useful for tests and diagnostics.
   *
   * @returns The skeleton count.
   */
  get size(): number {
    return this.bySkeleton.size;
  }
}
