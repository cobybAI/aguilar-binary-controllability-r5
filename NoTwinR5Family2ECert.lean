/-
  Aguilar/NoTwinR5Family2ECert.lean

  Kernel-verified (`decide`, zero `sorry`, zero `native_decide`) strict `< 1/3` conditional
  density certificates for `s' ∈ {1, 2, 3}` in:
  1. All 118 single-double-magnitude configurations.
  2. All 112 equal-magnitude `a` configurations (`|c_a| ≠ |c_u|`).
  Each entry's 17-bucket histogram `row` (`k ∈ [-8, 8]`) is kernel-verified against `count6Fast`
  (bridged to `count6L`), `G = row.sum` (bridged to `count6G_L`), and all `s' ∈ {1, 2, 3}` bounds
  are kernel-verified directly on `row`.
-/
import Aguilar.NoTwinR5Family2E

namespace AguilarBinaryControllability

open scoped BigOperators
open scoped Classical

def ch4 (n k : ℕ) : ℕ :=
  match n, k with
  | _, 0 => 1
  | 1, 1 => 1
  | 2, 1 => 2 | 2, 2 => 1
  | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1
  | 4, 1 => 4 | 4, 2 => 6 | 4, 3 => 4 | 4, 4 => 1
  | _, _ => 0

lemma ch4_eq_choose (n k : ℕ) (hn : n ≤ 4) (hk : k ≤ n) : ch4 n k = n.choose k := by
  have h : ∀ a ∈ List.range 5, ∀ b ∈ List.range 5, b ≤ a → ch4 a b = a.choose b := by decide
  exact h n (List.mem_range.mpr (by omega)) k (List.mem_range.mpr (by omega)) hk

def sumUpTo (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => f 0
  | m + 1 => sumUpTo m f + f (m + 1)

lemma sumUpTo_eq_sum (n : ℕ) (f : ℕ → ℕ) : sumUpTo n f = ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ m ih => rw [sumUpTo, ih, ← Finset.sum_range_succ]

/-- Fast pure-`ℕ` version of `count6L` with `k = (kp : ℤ) - 8`, `w0 = (w0p : ℤ) - (w0n : ℤ)`. -/
def count6Fast (npp npm np0 nmp nmm nm0 w0p w0n a0 kp : ℕ) : ℕ :=
  sumUpTo npp fun kpp =>
    sumUpTo npm fun kpm =>
      sumUpTo nmp fun kmp =>
        sumUpTo nmm fun kmm =>
          if (a0 + kpp + kmp + 8) == (kp + kpm + kmm) then
            (ch4 npp kpp * ch4 npm kpm * ch4 nmp kmp * ch4 nmm kmm) *
            sumUpTo np0 fun kp0 =>
              sumUpTo nm0 fun km0 =>
                if (w0p + kpp + kpm + kp0) != (w0n + kmp + kmm + km0) then
                  ch4 np0 kp0 * ch4 nm0 km0
                else 0
          else 0

lemma count6Fast_eq_count6L (npp npm np0 nmp nmm nm0 w0p w0n a0 kp : ℕ)
    (h1 : npp ≤ 4) (h2 : npm ≤ 4) (h3 : np0 ≤ 4) (h4 : nmp ≤ 4) (h5 : nmm ≤ 4) (h6 : nm0 ≤ 4) :
    count6Fast npp npm np0 nmp nmm nm0 w0p w0n a0 kp =
    count6L npp npm np0 nmp nmm nm0 ((w0p : ℤ) - (w0n : ℤ)) (a0 : ℤ) ((kp : ℤ) - 8) := by
  unfold count6Fast count6L
  simp only [sumUpTo_eq_sum, foldl_range_add_eq_sum]
  apply Finset.sum_congr rfl; intro kpp hkpp
  apply Finset.sum_congr rfl; intro kpm hkpm
  apply Finset.sum_congr rfl; intro kmp hkmp
  apply Finset.sum_congr rfl; intro kmm hkmm
  have hle1 : kpp ≤ npp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkpp)
  have hle2 : kpm ≤ npm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkpm)
  have hle4 : kmp ≤ nmp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkmp)
  have hle5 : kmm ≤ nmm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkmm)
  have ha_iff : ((a0 + kpp + kmp + 8 == kp + kpm + kmm) = true) ↔
      ((a0 : ℤ) + (kpp : ℤ) - (kpm : ℤ) + (kmp : ℤ) - (kmm : ℤ) = (kp : ℤ) - 8) := by
    simp only [beq_iff_eq]; omega
  by_cases ha : (a0 + kpp + kmp + 8 == kp + kpm + kmm) = true
  · rw [if_pos ha, if_pos (ha_iff.mp ha)]
    rw [ch4_eq_choose npp kpp h1 hle1, ch4_eq_choose npm kpm h2 hle2,
        ch4_eq_choose nmp kmp h4 hle4, ch4_eq_choose nmm kmm h5 hle5]
    congr 1
    apply Finset.sum_congr rfl; intro kp0 hkp0
    apply Finset.sum_congr rfl; intro km0 hkm0
    have hle3 : kp0 ≤ np0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkp0)
    have hle6 : km0 ≤ nm0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkm0)
    have hw_iff : ((w0p + kpp + kpm + kp0 != w0n + kmp + kmm + km0) = true) ↔
        (((w0p : ℤ) - (w0n : ℤ)) + (kpp : ℤ) + (kpm : ℤ) + (kp0 : ℤ) - (kmp : ℤ) - (kmm : ℤ) - (km0 : ℤ) ≠ 0) := by
      simp only [bne_iff_ne]; omega
    by_cases hw : (w0p + kpp + kpm + kp0 != w0n + kmp + kmm + km0) = true
    · rw [if_pos hw, if_pos (hw_iff.mp hw), ch4_eq_choose np0 kp0 h3 hle3, ch4_eq_choose nm0 km0 h6 hle6]
    · rw [if_neg hw, if_neg (fun h => hw (hw_iff.mpr h))]
  · rw [if_neg ha, if_neg (fun h => ha (ha_iff.mpr h))]

/-- Look up `c(k)` in a 17-entry table indexed by `k + 8 ∈ [0..16]`. -/
def rowAt (row : List ℕ) (k : ℤ) : ℕ :=
  if -8 ≤ k ∧ k ≤ 8 then row.getD (k + 8).toNat 0 else 0

lemma rowAt_of_eq_map (row : List ℕ) (f : ℕ → ℕ)
    (hrow : row = (List.range 17).map f) (k : ℤ) (hk : -8 ≤ k ∧ k ≤ 8) :
    rowAt row k = f (k + 8).toNat := by
  unfold rowAt
  rw [if_pos hk, hrow]
  have hlt : (k + 8).toNat < 17 := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  rfl

/-- Check all `s' ∈ {1, 2, 3}` bounds on a verified 17-entry single-double-mag histogram `row`. -/
def checkSDRowBounds (row : List ℕ) : Bool :=
  let G := row.sum
  let c := rowAt row
  let c0 := c 0
  let nzKeys : List ℤ := [-8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8]
  let M1 := nzKeys.foldl (fun acc k => max acc (c k)) 0
  let okBase := (3 * (c0 + M1) < 2 * G) && (3 * (3 * c0 + M1) < 8 * G) && (3 * (c0 + 3 * M1) < 8 * G)
  let okS2 := nzKeys.all (fun step =>
    ([0, 1, 2] : List ℤ).all (fun qu =>
      3 * (c (qu * step) + 2 * c ((qu - 1) * step) + c ((qu - 2) * step)) < 4 * G))
  let okS3 := nzKeys.all (fun step =>
    ([0, 1, 2, 3] : List ℤ).all (fun qu =>
      3 * (c (qu * step) + 3 * c ((qu - 1) * step) + 3 * c ((qu - 2) * step) + c ((qu - 3) * step)) < 8 * G))
  okBase && okS2 && okS3

/-- Check all `s' ∈ {1, 2, 3}` bounds on a verified 17-entry equal-mag `a` histogram `row`. -/
def checkEQRowBounds (row : List ℕ) : Bool :=
  let G := row.sum
  let c := rowAt row
  let c0 := c 0
  let nzKeys : List ℤ := [-8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8]
  let ge2Keys : List ℤ := [-8, -7, -6, -5, -4, -3, -2, 2, 3, 4, 5, 6, 7, 8]
  let M1 := nzKeys.foldl (fun acc k => max acc (c k)) 0
  let M1ge2 := ge2Keys.foldl (fun acc k => max acc (c k)) 0
  let okBase := (3 * (c0 + M1ge2) < 2 * G) && (3 * (c0 + M1) < 4 * G) && (3 * (2 * c0) < 4 * G) &&
                (3 * (3 * c0 + M1) < 8 * G) && (3 * (c0 + 3 * M1) < 8 * G)
  let okS2 := ge2Keys.all (fun step =>
    ([0, 1, 2] : List ℤ).all (fun qu =>
      3 * (c (qu * step) + 2 * c ((qu - 1) * step) + c ((qu - 2) * step)) < 4 * G))
  let okS3 := ge2Keys.all (fun step =>
    ([0, 1, 2, 3] : List ℤ).all (fun qu =>
      3 * (c (qu * step) + 3 * c ((qu - 1) * step) + 3 * c ((qu - 2) * step) + c ((qu - 3) * step)) < 8 * G))
  okBase && okS2 && okS3

structure SDEntry where
  s : ℕ
  q : ℕ
  wjPos : Bool
  npp : ℕ
  npm : ℕ
  nmp : ℕ
  nmm : ℕ
  row : List ℕ
deriving DecidableEq

structure EQEntry where
  s : ℕ
  q : ℕ
  npp : ℕ
  npm : ℕ
  nmp : ℕ
  nmm : ℕ
  row : List ℕ
deriving DecidableEq

def sdRowCompute (e : SDEntry) : List ℕ :=
  let P := (e.s - e.q) - (if e.wjPos then 1 else 0)
  let Q := e.q - (if e.wjPos then 0 else 1)
  let np0 := P - e.npp - e.npm
  let nm0 := Q - e.nmp - e.nmm
  let w0p := if e.wjPos then 1 else 0
  let w0n := if e.wjPos then 0 else 1
  (List.range 17).map (fun kp =>
    count6Fast e.npp e.npm np0 e.nmp e.nmm nm0 0 0 0 kp +
    count6Fast e.npp e.npm np0 e.nmp e.nmm nm0 w0p w0n 2 kp)

def eqRowCompute (e : EQEntry) : List ℕ :=
  let P := e.s - e.q
  let Q := e.q
  let np0 := P - e.npp - e.npm
  let nm0 := Q - e.nmp - e.nmm
  (List.range 17).map (fun kp =>
    count6Fast e.npp e.npm np0 e.nmp e.nmm nm0 0 0 0 kp)

def sdTable : List SDEntry := [
  ⟨3, 1, false, 2, 0, 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 0]⟩,
  ⟨3, 1, true, 0, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 0]⟩,
  ⟨3, 2, false, 1, 0, 0, 1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 0]⟩,
  ⟨3, 2, true, 0, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 0]⟩,
  ⟨4, 2, false, 1, 0, 0, 1, [0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 2, 1, 0, 0, 0, 0, 0]⟩,
  ⟨4, 2, false, 2, 0, 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 2, 1, 0, 0, 0, 0]⟩,
  ⟨4, 2, true, 0, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 2, 1, 0, 0, 0, 0]⟩,
  ⟨4, 2, true, 0, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 2, 1, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, false, 1, 0, 0, 1, [0, 0, 0, 0, 0, 0, 0, 2, 6, 7, 4, 3, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, false, 2, 0, 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 7, 4, 3, 0, 0, 0, 0]⟩,
  ⟨5, 2, false, 2, 1, 0, 1, [0, 0, 0, 0, 0, 0, 0, 4, 4, 5, 7, 1, 1, 0, 0, 0, 0]⟩,
  ⟨5, 2, false, 3, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 5, 7, 1, 1, 0, 0]⟩,
  ⟨5, 2, true, 0, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 7, 6, 2, 0, 0, 0, 0]⟩,
  ⟨5, 2, true, 0, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 3, 4, 7, 6, 2, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, true, 0, 2, 0, 0, [0, 0, 0, 0, 0, 0, 3, 4, 7, 6, 2, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, true, 0, 2, 1, 1, [0, 0, 0, 0, 0, 1, 1, 7, 5, 4, 4, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, true, 1, 1, 2, 0, [0, 0, 0, 0, 0, 0, 0, 1, 1, 7, 5, 4, 4, 0, 0, 0, 0]⟩,
  ⟨5, 3, false, 0, 0, 0, 2, [0, 0, 0, 0, 0, 0, 3, 4, 7, 6, 2, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, false, 1, 0, 0, 1, [0, 0, 0, 0, 0, 0, 0, 3, 4, 7, 6, 2, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, false, 1, 1, 0, 2, [0, 0, 0, 0, 0, 1, 1, 7, 5, 4, 4, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, false, 2, 0, 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 7, 6, 2, 0, 0, 0, 0]⟩,
  ⟨5, 3, false, 2, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 1, 1, 7, 5, 4, 4, 0, 0, 0, 0]⟩,
  ⟨5, 3, true, 0, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 7, 4, 3, 0, 0, 0, 0]⟩,
  ⟨5, 3, true, 0, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 2, 6, 7, 4, 3, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, true, 0, 1, 2, 1, [0, 0, 0, 0, 0, 0, 0, 4, 4, 5, 7, 1, 1, 0, 0, 0, 0]⟩,
  ⟨5, 3, true, 1, 0, 3, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 5, 7, 1, 1, 0, 0]⟩,
  ⟨6, 3, false, 0, 0, 0, 2, [0, 0, 0, 0, 0, 0, 5, 10, 14, 10, 5, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, false, 1, 0, 0, 1, [0, 0, 0, 0, 0, 0, 0, 5, 10, 14, 10, 5, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, false, 1, 1, 0, 2, [0, 0, 0, 0, 0, 1, 5, 11, 10, 11, 5, 1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, false, 2, 0, 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 5, 10, 14, 10, 5, 0, 0, 0, 0]⟩,
  ⟨6, 3, false, 2, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 1, 5, 11, 10, 11, 5, 1, 0, 0, 0]⟩,
  ⟨6, 3, false, 2, 1, 0, 1, [0, 0, 0, 0, 0, 0, 1, 5, 11, 10, 11, 5, 1, 0, 0, 0, 0]⟩,
  ⟨6, 3, false, 3, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 11, 10, 11, 5, 1, 0, 0]⟩,
  ⟨6, 3, true, 0, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 5, 10, 14, 10, 5, 0, 0, 0, 0]⟩,
  ⟨6, 3, true, 0, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 5, 10, 14, 10, 5, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, true, 0, 1, 2, 1, [0, 0, 0, 0, 0, 0, 1, 5, 11, 10, 11, 5, 1, 0, 0, 0, 0]⟩,
  ⟨6, 3, true, 0, 2, 0, 0, [0, 0, 0, 0, 0, 0, 5, 10, 14, 10, 5, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, true, 0, 2, 1, 1, [0, 0, 0, 0, 0, 1, 5, 11, 10, 11, 5, 1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, true, 1, 0, 3, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 11, 10, 11, 5, 1, 0, 0]⟩,
  ⟨6, 3, true, 1, 1, 2, 0, [0, 0, 0, 0, 0, 0, 0, 1, 5, 11, 10, 11, 5, 1, 0, 0, 0]⟩,
  ⟨7, 3, false, 0, 0, 0, 2, [0, 0, 0, 0, 0, 0, 10, 24, 27, 20, 12, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, false, 1, 0, 0, 1, [0, 0, 0, 0, 0, 0, 0, 10, 24, 27, 20, 12, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, false, 1, 1, 0, 2, [0, 0, 0, 0, 0, 2, 12, 21, 23, 22, 10, 3, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, false, 2, 0, 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 10, 24, 27, 20, 12, 0, 0, 0, 0]⟩,
  ⟨7, 3, false, 2, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 2, 12, 21, 23, 22, 10, 3, 0, 0, 0]⟩,
  ⟨7, 3, false, 2, 1, 0, 1, [0, 0, 0, 0, 0, 0, 2, 12, 21, 23, 22, 10, 3, 0, 0, 0, 0]⟩,
  ⟨7, 3, false, 2, 2, 0, 2, [0, 0, 0, 0, 0, 6, 8, 22, 24, 14, 16, 2, 1, 0, 0, 0, 0]⟩,
  ⟨7, 3, false, 3, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 2, 12, 21, 23, 22, 10, 3, 0, 0]⟩,
  ⟨7, 3, false, 3, 1, 0, 0, [0, 0, 0, 0, 0, 0, 0, 2, 12, 21, 23, 22, 10, 3, 0, 0, 0]⟩,
  ⟨7, 3, false, 3, 1, 1, 1, [0, 0, 0, 0, 0, 0, 0, 6, 8, 22, 24, 14, 16, 2, 1, 0, 0]⟩,
  ⟨7, 3, false, 4, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 8, 22, 24, 14, 16, 2, 1]⟩,
  ⟨7, 3, true, 0, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 12, 20, 27, 24, 10, 0, 0, 0, 0]⟩,
  ⟨7, 3, true, 0, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 12, 20, 27, 24, 10, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, true, 0, 1, 2, 1, [0, 0, 0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0, 0, 0]⟩,
  ⟨7, 3, true, 0, 2, 0, 0, [0, 0, 0, 0, 0, 0, 12, 20, 27, 24, 10, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, true, 0, 2, 1, 1, [0, 0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, true, 0, 3, 0, 1, [0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, true, 0, 3, 1, 2, [0, 0, 0, 1, 2, 16, 14, 24, 22, 8, 6, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, true, 1, 0, 3, 0, [0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0]⟩,
  ⟨7, 3, true, 1, 1, 2, 0, [0, 0, 0, 0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0, 0]⟩,
  ⟨7, 3, true, 1, 2, 1, 0, [0, 0, 0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0, 0, 0]⟩,
  ⟨7, 3, true, 1, 2, 2, 1, [0, 0, 0, 0, 0, 1, 2, 16, 14, 24, 22, 8, 6, 0, 0, 0, 0]⟩,
  ⟨7, 3, true, 2, 1, 3, 0, [0, 0, 0, 0, 0, 0, 0, 1, 2, 16, 14, 24, 22, 8, 6, 0, 0]⟩,
  ⟨7, 4, false, 0, 0, 0, 2, [0, 0, 0, 0, 0, 0, 12, 20, 27, 24, 10, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, false, 0, 1, 0, 3, [0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, false, 1, 0, 0, 1, [0, 0, 0, 0, 0, 0, 0, 12, 20, 27, 24, 10, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, false, 1, 0, 1, 2, [0, 0, 0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0, 0, 0]⟩,
  ⟨7, 4, false, 1, 1, 0, 2, [0, 0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, false, 1, 2, 0, 3, [0, 0, 0, 1, 2, 16, 14, 24, 22, 8, 6, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, false, 2, 0, 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 12, 20, 27, 24, 10, 0, 0, 0, 0]⟩,
  ⟨7, 4, false, 2, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0, 0]⟩,
  ⟨7, 4, false, 2, 1, 0, 1, [0, 0, 0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0, 0, 0]⟩,
  ⟨7, 4, false, 2, 1, 1, 2, [0, 0, 0, 0, 0, 1, 2, 16, 14, 24, 22, 8, 6, 0, 0, 0, 0]⟩,
  ⟨7, 4, false, 3, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 22, 23, 21, 12, 2, 0, 0]⟩,
  ⟨7, 4, false, 3, 0, 2, 1, [0, 0, 0, 0, 0, 0, 0, 1, 2, 16, 14, 24, 22, 8, 6, 0, 0]⟩,
  ⟨7, 4, true, 0, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 10, 24, 27, 20, 12, 0, 0, 0, 0]⟩,
  ⟨7, 4, true, 0, 0, 3, 1, [0, 0, 0, 0, 0, 0, 0, 2, 12, 21, 23, 22, 10, 3, 0, 0, 0]⟩,
  ⟨7, 4, true, 0, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 10, 24, 27, 20, 12, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, true, 0, 1, 2, 1, [0, 0, 0, 0, 0, 0, 2, 12, 21, 23, 22, 10, 3, 0, 0, 0, 0]⟩,
  ⟨7, 4, true, 0, 2, 0, 0, [0, 0, 0, 0, 0, 0, 10, 24, 27, 20, 12, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, true, 0, 2, 1, 1, [0, 0, 0, 0, 0, 2, 12, 21, 23, 22, 10, 3, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, true, 0, 2, 2, 2, [0, 0, 0, 0, 0, 6, 8, 22, 24, 14, 16, 2, 1, 0, 0, 0, 0]⟩,
  ⟨7, 4, true, 1, 0, 3, 0, [0, 0, 0, 0, 0, 0, 0, 0, 2, 12, 21, 23, 22, 10, 3, 0, 0]⟩,
  ⟨7, 4, true, 1, 1, 2, 0, [0, 0, 0, 0, 0, 0, 0, 2, 12, 21, 23, 22, 10, 3, 0, 0, 0]⟩,
  ⟨7, 4, true, 1, 1, 3, 1, [0, 0, 0, 0, 0, 0, 0, 6, 8, 22, 24, 14, 16, 2, 1, 0, 0]⟩,
  ⟨7, 4, true, 2, 0, 4, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 8, 22, 24, 14, 16, 2, 1]⟩,
  ⟨8, 4, false, 0, 0, 0, 2, [0, 0, 0, 0, 0, 0, 22, 44, 54, 44, 22, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, false, 0, 1, 0, 3, [0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, false, 1, 0, 0, 1, [0, 0, 0, 0, 0, 0, 0, 22, 44, 54, 44, 22, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, false, 1, 0, 1, 2, [0, 0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0, 0]⟩,
  ⟨8, 4, false, 1, 1, 0, 2, [0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, false, 1, 2, 0, 3, [0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, false, 2, 0, 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 22, 44, 54, 44, 22, 0, 0, 0, 0]⟩,
  ⟨8, 4, false, 2, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0]⟩,
  ⟨8, 4, false, 2, 1, 0, 1, [0, 0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0, 0]⟩,
  ⟨8, 4, false, 2, 1, 1, 2, [0, 0, 0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1, 0, 0, 0]⟩,
  ⟨8, 4, false, 2, 2, 0, 2, [0, 0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1, 0, 0, 0, 0]⟩,
  ⟨8, 4, false, 3, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0]⟩,
  ⟨8, 4, false, 3, 0, 2, 1, [0, 0, 0, 0, 0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1, 0]⟩,
  ⟨8, 4, false, 3, 1, 0, 0, [0, 0, 0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0]⟩,
  ⟨8, 4, false, 3, 1, 1, 1, [0, 0, 0, 0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1, 0, 0]⟩,
  ⟨8, 4, false, 4, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1]⟩,
  ⟨8, 4, true, 0, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 22, 44, 54, 44, 22, 0, 0, 0, 0]⟩,
  ⟨8, 4, true, 0, 0, 3, 1, [0, 0, 0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0]⟩,
  ⟨8, 4, true, 0, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 22, 44, 54, 44, 22, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, true, 0, 1, 2, 1, [0, 0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0, 0]⟩,
  ⟨8, 4, true, 0, 2, 0, 0, [0, 0, 0, 0, 0, 0, 22, 44, 54, 44, 22, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, true, 0, 2, 1, 1, [0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, true, 0, 2, 2, 2, [0, 0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1, 0, 0, 0, 0]⟩,
  ⟨8, 4, true, 0, 3, 0, 1, [0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, true, 0, 3, 1, 2, [0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, true, 1, 0, 3, 0, [0, 0, 0, 0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0]⟩,
  ⟨8, 4, true, 1, 1, 2, 0, [0, 0, 0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0]⟩,
  ⟨8, 4, true, 1, 1, 3, 1, [0, 0, 0, 0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1, 0, 0]⟩,
  ⟨8, 4, true, 1, 2, 1, 0, [0, 0, 0, 0, 0, 0, 5, 22, 43, 46, 43, 22, 5, 0, 0, 0, 0]⟩,
  ⟨8, 4, true, 1, 2, 2, 1, [0, 0, 0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1, 0, 0, 0]⟩,
  ⟨8, 4, true, 2, 0, 4, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1]⟩,
  ⟨8, 4, true, 2, 1, 3, 0, [0, 0, 0, 0, 0, 0, 0, 1, 8, 24, 36, 48, 36, 24, 8, 1, 0]⟩
]

def eqTable : List EQEntry := [
  ⟨3, 1, 0, 1, 0, 1, [0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨3, 1, 1, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨3, 1, 1, 1, 0, 0, [0, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨3, 2, 0, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨3, 2, 0, 1, 0, 1, [0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨3, 2, 1, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨4, 2, 0, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 2, 6, 2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨4, 2, 0, 1, 0, 1, [0, 0, 0, 0, 0, 0, 2, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨4, 2, 0, 2, 0, 2, [0, 0, 0, 0, 0, 4, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨4, 2, 1, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 2, 0, 0, 0, 0, 0, 0]⟩,
  ⟨4, 2, 1, 1, 0, 0, [0, 0, 0, 0, 0, 0, 0, 2, 6, 2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨4, 2, 1, 1, 1, 1, [0, 0, 0, 0, 0, 0, 0, 4, 2, 4, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨4, 2, 2, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 4, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, 0, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 5, 12, 5, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, 0, 1, 0, 1, [0, 0, 0, 0, 0, 0, 5, 12, 5, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, 0, 2, 0, 2, [0, 0, 0, 0, 1, 6, 8, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, 1, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 5, 12, 5, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, 1, 1, 0, 0, [0, 0, 0, 0, 0, 0, 0, 5, 12, 5, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, 1, 1, 1, 1, [0, 0, 0, 0, 0, 0, 1, 6, 8, 6, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, 1, 2, 0, 1, [0, 0, 0, 0, 0, 1, 6, 8, 6, 1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 2, 2, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 8, 6, 1, 0, 0, 0, 0]⟩,
  ⟨5, 2, 2, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 1, 6, 8, 6, 1, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, 0, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 5, 12, 5, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, 0, 1, 0, 1, [0, 0, 0, 0, 0, 0, 5, 12, 5, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, 0, 1, 1, 2, [0, 0, 0, 0, 0, 1, 6, 8, 6, 1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, 0, 2, 0, 2, [0, 0, 0, 0, 1, 6, 8, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, 1, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 5, 12, 5, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, 1, 0, 2, 1, [0, 0, 0, 0, 0, 0, 0, 1, 6, 8, 6, 1, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, 1, 1, 0, 0, [0, 0, 0, 0, 0, 0, 0, 5, 12, 5, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, 1, 1, 1, 1, [0, 0, 0, 0, 0, 0, 1, 6, 8, 6, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨5, 3, 2, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 8, 6, 1, 0, 0, 0, 0]⟩,
  ⟨6, 3, 0, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 10, 24, 10, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 0, 1, 0, 1, [0, 0, 0, 0, 0, 0, 10, 24, 10, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 0, 1, 1, 2, [0, 0, 0, 0, 0, 2, 12, 16, 12, 2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 0, 2, 0, 2, [0, 0, 0, 0, 2, 12, 16, 12, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 0, 3, 0, 3, [0, 0, 0, 6, 6, 20, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 1, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 10, 24, 10, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 1, 0, 2, 1, [0, 0, 0, 0, 0, 0, 0, 2, 12, 16, 12, 2, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 1, 1, 0, 0, [0, 0, 0, 0, 0, 0, 0, 10, 24, 10, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 1, 1, 1, 1, [0, 0, 0, 0, 0, 0, 2, 12, 16, 12, 2, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 1, 2, 0, 1, [0, 0, 0, 0, 0, 2, 12, 16, 12, 2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 1, 2, 1, 2, [0, 0, 0, 0, 0, 6, 6, 20, 6, 6, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 2, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 2, 12, 16, 12, 2, 0, 0, 0, 0]⟩,
  ⟨6, 3, 2, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 2, 12, 16, 12, 2, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 2, 1, 2, 1, [0, 0, 0, 0, 0, 0, 0, 6, 6, 20, 6, 6, 0, 0, 0, 0, 0]⟩,
  ⟨6, 3, 3, 0, 3, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 20, 6, 6, 0, 0, 0]⟩,
  ⟨7, 3, 0, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 22, 49, 22, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 0, 1, 0, 1, [0, 0, 0, 0, 0, 0, 22, 49, 22, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 0, 1, 1, 2, [0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 0, 2, 0, 2, [0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 0, 3, 0, 3, [0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 1, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 22, 49, 22, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 1, 0, 2, 1, [0, 0, 0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 1, 1, 0, 0, [0, 0, 0, 0, 0, 0, 0, 22, 49, 22, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 1, 1, 1, 1, [0, 0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 1, 2, 0, 1, [0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 1, 2, 1, 2, [0, 0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 1, 3, 0, 2, [0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 2, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0]⟩,
  ⟨7, 3, 2, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 2, 1, 2, 1, [0, 0, 0, 0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0, 0]⟩,
  ⟨7, 3, 2, 2, 0, 0, [0, 0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 2, 2, 1, 1, [0, 0, 0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0, 0, 0]⟩,
  ⟨7, 3, 3, 0, 3, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0]⟩,
  ⟨7, 3, 3, 1, 2, 0, [0, 0, 0, 0, 0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0]⟩,
  ⟨7, 4, 0, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 22, 49, 22, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 0, 0, 2, 2, [0, 0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 0, 1, 0, 1, [0, 0, 0, 0, 0, 0, 22, 49, 22, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 0, 1, 1, 2, [0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 0, 2, 0, 2, [0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 0, 2, 1, 3, [0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 0, 3, 0, 3, [0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 1, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 22, 49, 22, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 1, 0, 2, 1, [0, 0, 0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 1, 1, 0, 0, [0, 0, 0, 0, 0, 0, 0, 22, 49, 22, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 1, 1, 1, 1, [0, 0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 1, 1, 2, 2, [0, 0, 0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 1, 2, 0, 1, [0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 1, 2, 1, 2, [0, 0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 2, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0]⟩,
  ⟨7, 4, 2, 0, 3, 1, [0, 0, 0, 0, 0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0]⟩,
  ⟨7, 4, 2, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 5, 24, 35, 24, 5, 0, 0, 0, 0, 0]⟩,
  ⟨7, 4, 2, 1, 2, 1, [0, 0, 0, 0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0, 0, 0]⟩,
  ⟨7, 4, 3, 0, 3, 0, [0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 21, 31, 21, 9, 1, 0, 0]⟩,
  ⟨8, 4, 0, 0, 1, 1, [0, 0, 0, 0, 0, 0, 0, 44, 98, 44, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 0, 0, 2, 2, [0, 0, 0, 0, 0, 0, 10, 48, 70, 48, 10, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 0, 1, 0, 1, [0, 0, 0, 0, 0, 0, 44, 98, 44, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 0, 1, 1, 2, [0, 0, 0, 0, 0, 10, 48, 70, 48, 10, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 0, 2, 0, 2, [0, 0, 0, 0, 10, 48, 70, 48, 10, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 0, 2, 1, 3, [0, 0, 0, 2, 18, 42, 62, 42, 18, 2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 0, 3, 0, 3, [0, 0, 2, 18, 42, 62, 42, 18, 2, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 0, 4, 0, 4, [0, 8, 12, 56, 34, 56, 12, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 1, 0, 1, 0, [0, 0, 0, 0, 0, 0, 0, 0, 44, 98, 44, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 1, 0, 2, 1, [0, 0, 0, 0, 0, 0, 0, 10, 48, 70, 48, 10, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 1, 1, 0, 0, [0, 0, 0, 0, 0, 0, 0, 44, 98, 44, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 1, 1, 1, 1, [0, 0, 0, 0, 0, 0, 10, 48, 70, 48, 10, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 1, 1, 2, 2, [0, 0, 0, 0, 0, 2, 18, 42, 62, 42, 18, 2, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 1, 2, 0, 1, [0, 0, 0, 0, 0, 10, 48, 70, 48, 10, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 1, 2, 1, 2, [0, 0, 0, 0, 2, 18, 42, 62, 42, 18, 2, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 1, 3, 0, 2, [0, 0, 0, 2, 18, 42, 62, 42, 18, 2, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 1, 3, 1, 3, [0, 0, 0, 8, 12, 56, 34, 56, 12, 8, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 2, 0, 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 10, 48, 70, 48, 10, 0, 0, 0, 0]⟩,
  ⟨8, 4, 2, 0, 3, 1, [0, 0, 0, 0, 0, 0, 0, 2, 18, 42, 62, 42, 18, 2, 0, 0, 0]⟩,
  ⟨8, 4, 2, 1, 1, 0, [0, 0, 0, 0, 0, 0, 0, 10, 48, 70, 48, 10, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 2, 1, 2, 1, [0, 0, 0, 0, 0, 0, 2, 18, 42, 62, 42, 18, 2, 0, 0, 0, 0]⟩,
  ⟨8, 4, 2, 2, 0, 0, [0, 0, 0, 0, 0, 0, 10, 48, 70, 48, 10, 0, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 2, 2, 1, 1, [0, 0, 0, 0, 0, 2, 18, 42, 62, 42, 18, 2, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 2, 2, 2, 2, [0, 0, 0, 0, 0, 8, 12, 56, 34, 56, 12, 8, 0, 0, 0, 0, 0]⟩,
  ⟨8, 4, 3, 0, 3, 0, [0, 0, 0, 0, 0, 0, 0, 0, 2, 18, 42, 62, 42, 18, 2, 0, 0]⟩,
  ⟨8, 4, 3, 1, 2, 0, [0, 0, 0, 0, 0, 0, 0, 2, 18, 42, 62, 42, 18, 2, 0, 0, 0]⟩,
  ⟨8, 4, 3, 1, 3, 1, [0, 0, 0, 0, 0, 0, 0, 8, 12, 56, 34, 56, 12, 8, 0, 0, 0]⟩,
  ⟨8, 4, 4, 0, 4, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 12, 56, 34, 56, 12, 8, 0]⟩
]

-- 1. Verify all bounds on concrete literal rows (instant!)
set_option maxHeartbeats 800000 in
lemma sdTable_bounds : sdTable.all (fun e => checkSDRowBounds e.row) = true := by decide

set_option maxHeartbeats 800000 in
lemma eqTable_bounds : eqTable.all (fun e => checkEQRowBounds e.row) = true := by decide

-- 2. Verify exhaustiveness (no count6Fast calls, instant!)
def sdValid (s q : ℕ) (wjPos : Bool) (npp npm nmp nmm : ℕ) : Bool :=
  let P := (s - q) - (if wjPos then 1 else 0)
  let Q := q - (if wjPos then 0 else 1)
  let orthOk : Bool := if wjPos then 2 + npp + nmm == npm + nmp else npp + nmm == 2 + npm + nmp
  npp + npm ≤ P && nmp + nmm ≤ Q && npp + npm + nmp + nmm ≥ 2 && orthOk

def eqValid (s q npp npm nmp nmm : ℕ) : Bool :=
  let P := s - q
  let Q := q
  npp + npm ≤ P && nmp + nmm ≤ Q && npp + npm + nmp + nmm ≥ 1 && npp + nmm == npm + nmp

set_option maxHeartbeats 400000 in
lemma sdTable_exhaustive_bool :
    ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)).all (fun p =>
      ([false, true] : List Bool).all (fun wjPos =>
        (List.range 5).all (fun npp =>
          (List.range 5).all (fun npm =>
            (List.range 5).all (fun nmp =>
              (List.range 5).all (fun nmm =>
                !(sdValid p.1 p.2 wjPos npp npm nmp nmm) ||
                sdTable.any (fun e => e.s == p.1 && e.q == p.2 && e.wjPos == wjPos &&
                  e.npp == npp && e.npm == npm && e.nmp == nmp && e.nmm == nmm))))))) = true := by
  decide

set_option maxHeartbeats 400000 in
lemma eqTable_exhaustive_bool :
    ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)).all (fun p =>
      (List.range 5).all (fun npp =>
        (List.range 5).all (fun npm =>
          (List.range 5).all (fun nmp =>
            (List.range 5).all (fun nmm =>
              !(eqValid p.1 p.2 npp npm nmp nmm) ||
              eqTable.any (fun e => e.s == p.1 && e.q == p.2 &&
                e.npp == npp && e.npm == npm && e.nmp == nmp && e.nmm == nmm)))))) = true := by
  decide

-- 3. Verify every row matches sdRowCompute / eqRowCompute in small chunks
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_0 : ((sdTable.drop 0).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_1 : ((sdTable.drop 10).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_2 : ((sdTable.drop 20).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_3 : ((sdTable.drop 30).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_4 : ((sdTable.drop 40).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_5 : ((sdTable.drop 50).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_6 : ((sdTable.drop 60).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_7 : ((sdTable.drop 70).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_8 : ((sdTable.drop 80).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_9 : ((sdTable.drop 90).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_10 : ((sdTable.drop 100).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma sd_rows_chunk_11 : ((sdTable.drop 110).take 10).all (fun e => e.row == sdRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_0 : ((eqTable.drop 0).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_1 : ((eqTable.drop 10).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_2 : ((eqTable.drop 20).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_3 : ((eqTable.drop 30).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_4 : ((eqTable.drop 40).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_5 : ((eqTable.drop 50).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_6 : ((eqTable.drop 60).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_7 : ((eqTable.drop 70).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_8 : ((eqTable.drop 80).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_9 : ((eqTable.drop 90).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_10 : ((eqTable.drop 100).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide
set_option maxHeartbeats 800000 in
private lemma eq_rows_chunk_11 : ((eqTable.drop 110).take 10).all (fun e => e.row == eqRowCompute e) = true := by decide

private lemma list_all_of_chunks {α : Type*} (L : List α) (p : α → Bool)
    (hchunks : ∀ c, c * 10 < L.length → ((L.drop (c * 10)).take 10).all p = true) :
    L.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hc : (i / 10) * 10 < L.length := by omega
  have hall := List.all_eq_true.mp (hchunks (i / 10) hc)
  have hmem : L[i] ∈ (L.drop ((i / 10) * 10)).take 10 := by
    rw [List.mem_iff_getElem]
    refine ⟨i % 10, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega
  exact hall _ hmem

lemma sdTable_rows_valid : sdTable.all (fun e => e.row == sdRowCompute e) = true := by
  apply list_all_of_chunks sdTable _
  intro c hc
  have hlen : sdTable.length = 118 := rfl
  have hc12 : c < 12 := by omega
  interval_cases c
  · exact sd_rows_chunk_0
  · exact sd_rows_chunk_1
  · exact sd_rows_chunk_2
  · exact sd_rows_chunk_3
  · exact sd_rows_chunk_4
  · exact sd_rows_chunk_5
  · exact sd_rows_chunk_6
  · exact sd_rows_chunk_7
  · exact sd_rows_chunk_8
  · exact sd_rows_chunk_9
  · exact sd_rows_chunk_10
  · exact sd_rows_chunk_11

lemma eqTable_rows_valid : eqTable.all (fun e => e.row == eqRowCompute e) = true := by
  apply list_all_of_chunks eqTable _
  intro c hc
  have hlen : eqTable.length = 112 := rfl
  have hc12 : c < 12 := by omega
  interval_cases c
  · exact eq_rows_chunk_0
  · exact eq_rows_chunk_1
  · exact eq_rows_chunk_2
  · exact eq_rows_chunk_3
  · exact eq_rows_chunk_4
  · exact eq_rows_chunk_5
  · exact eq_rows_chunk_6
  · exact eq_rows_chunk_7
  · exact eq_rows_chunk_8
  · exact eq_rows_chunk_9
  · exact eq_rows_chunk_10
  · exact eq_rows_chunk_11

end AguilarBinaryControllability
