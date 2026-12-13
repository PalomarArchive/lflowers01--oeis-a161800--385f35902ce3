/-
Copyright 2026 Lucas Daniel Flowers

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import A161800.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standalone `Defs`-Only Audit & Initial-Value Engine (`OEIS A161800`–`A161804`)

Without importing `A161800.Theta3` or `A161800.ExpEuler`, this module establishes:
1. A computable rational ODE sequence `odeRatCoeff` and strong-induction uniqueness for any
   `E : PowerSeries ℚ` (and `A : PowerSeries ℤ` via `toRatPowerSeries`) satisfying the
   `eulerTheta` differential equation.
2. A computable square indicator `isNatSq` and logarithmic-derivative recursion `sqLogCoeff`
   matching `OEIS A162552`, proved equal to `unitLogDerivCoeff squaresSeries` on `1..8`.
3. Kernel-checked (`decide` / `norm_num`) OEIS prefix locks for `A161800` (`0..13`),
   `A161803` (`0..7`), and `A161804` (`0..5`), packaged as `hanna_cluster_initial_values_of_ode`.
4. Arithmetic sanity locks on `a002129`, `a006519`, `a038500`, `commonFactorFExp`, and `oblongExp`.
-/

@[expose] public section

namespace OeisA161800

/-! ### 1. Computable Rational ODE Sequence & Strong-Induction Uniqueness -/

/-- Total list index helper avoiding library deprecation churn. -/
def listGetOr {α : Type*} : List α → ℕ → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, k + 1, d => listGetOr xs k d

theorem listGetOr_append_left {α : Type*} (xs ys : List α) {k : ℕ}
    (hk : k < xs.length) (d : α) :
    listGetOr (xs ++ ys) k d = listGetOr xs k d := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons _ xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hk)

theorem listGetOr_append_singleton {α : Type*} (xs : List α) (y d : α) {m : ℕ}
    (hm : xs.length = m) :
    listGetOr (xs ++ [y]) m d = y := by
  subst hm
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact ih

/-- Memoized prefix table `[a_0, ..., a_n]` for `k * a_k = ∑_{j=1}^k c_j * a_{k - j}`. -/
def odeRatTable (c : ℕ → ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 =>
    let tbl := odeRatTable c n
    let next :=
      (∑ j ∈ Finset.Icc 1 (n + 1), c j * listGetOr tbl (n + 1 - j) 0) / ((n + 1 : ℕ) : ℚ)
    tbl ++ [next]

/-- Computable rational ODE sequence solving `0 ↦ 1` and
`n + 1 ↦ (∑ j ∈ Finset.Icc 1 (n + 1), c j * odeRatCoeff c (n + 1 - j)) / (n + 1)`. -/
def odeRatCoeff (c : ℕ → ℚ) (n : ℕ) : ℚ :=
  listGetOr (odeRatTable c n) n 0

theorem odeRatTable_length (c : ℕ → ℚ) (n : ℕ) :
    (odeRatTable c n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [odeRatTable, ih]

theorem odeRatTable_get_of_le (c : ℕ → ℚ) {k m n : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ n) :
    listGetOr (odeRatTable c n) k 0 = listGetOr (odeRatTable c m) k 0 := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hk : k < (odeRatTable c n).length := by
        rw [odeRatTable_length]; omega
      dsimp only [odeRatTable]
      rw [listGetOr_append_left _ _ hk, ih hmn']

@[simp]
theorem odeRatCoeff_zero (c : ℕ → ℚ) : odeRatCoeff c 0 = 1 := rfl

theorem odeRatCoeff_succ (c : ℕ → ℚ) (n : ℕ) :
    odeRatCoeff c (n + 1) =
      (∑ j ∈ Finset.Icc 1 (n + 1), c j * odeRatCoeff c (n + 1 - j)) / ((n + 1 : ℕ) : ℚ) := by
  unfold odeRatCoeff
  dsimp only [odeRatTable]
  rw [listGetOr_append_singleton _ _ _ (odeRatTable_length c n)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [odeRatTable_get_of_le c (le_refl _) (by omega)]

theorem odeRatCoeff_congr {c₁ c₂ : ℕ → ℚ} {n : ℕ}
    (h : ∀ j ∈ Finset.Icc 1 n, c₁ j = c₂ j) :
    odeRatCoeff c₁ n = odeRatCoeff c₂ n := by
  suffices hall : ∀ N k, k ≤ N →
      (∀ j ∈ Finset.Icc 1 k, c₁ j = c₂ j) → odeRatCoeff c₁ k = odeRatCoeff c₂ k from
    hall n n (le_refl n) h
  intro N
  induction N with
  | zero =>
    intro k hk _
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ N ih =>
    intro k hk hck
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rw [odeRatCoeff_succ, odeRatCoeff_succ]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_mem : 1 ≤ j ∧ j ≤ N + 1 := Finset.mem_Icc.mp hj
      rw [hck j hj, ih (N + 1 - j) (by omega)]
      intro i hi
      have hi_mem : 1 ≤ i ∧ i ≤ N + 1 - j := Finset.mem_Icc.mp hi
      exact hck i (Finset.mem_Icc.mpr ⟨hi_mem.1, by omega⟩)
    · exact ih k (Nat.lt_succ_iff.mp hlt) hck

theorem eulerTheta_coeff {R : Type*} [CommSemiring R] (f : PowerSeries R) (n : ℕ) :
    (eulerTheta f).coeff n = f.coeff n * (n : R) := by
  cases n with
  | zero =>
    change PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.derivative f) = _
    rw [PowerSeries.coeff_zero_X_mul, Nat.cast_zero, mul_zero]
  | succ n =>
    change PowerSeries.coeff (n + 1) (PowerSeries.X * PowerSeries.derivative f) = _
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ]

private theorem eulerTheta_ratLogSeries (c : ℕ → ℚ) :
    eulerTheta (ratLogSeries c) = PowerSeries.mk fun n => if n = 0 then 0 else c n := by
  ext n
  rw [eulerTheta_coeff, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [ratLogSeries]
  | succ n =>
    change PowerSeries.coeff (n + 1) (ratLogSeries c) * ((n + 1 : ℕ) : ℚ) = _
    rw [ratLogSeries, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n)]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

theorem coeff_mul_eq_sum_range {R : Type*} [Semiring R] (n : ℕ) (φ ψ : PowerSeries R) :
    PowerSeries.coeff n (φ * ψ) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i φ * PowerSeries.coeff (n - i) ψ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  rfl

/-- Any `E : PowerSeries ℚ` with constant term `1` solving `eulerTheta E = C_c * E` has
coefficients uniquely given by `odeRatCoeff c`. -/
theorem coeff_eq_odeRatCoeff_of_eulerTheta (c : ℕ → ℚ) (E : PowerSeries ℚ)
    (h0 : PowerSeries.constantCoeff E = 1)
    (hode : eulerTheta E = (PowerSeries.mk fun n => if n = 0 then 0 else c n) * E) :
    ∀ n : ℕ, E.coeff n = odeRatCoeff c n := by
  suffices hall : ∀ N n, n ≤ N → E.coeff n = odeRatCoeff c n from
    fun n => hall n n (le_refl n)
  intro N
  induction N with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0
    change PowerSeries.coeff 0 E = _
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, odeRatCoeff_zero]
  | succ N ih =>
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · have hstep := congrArg (fun s : PowerSeries ℚ => s.coeff (N + 1)) hode
      rw [eulerTheta_coeff] at hstep
      change E.coeff (N + 1) * ((N + 1 : ℕ) : ℚ) =
        PowerSeries.coeff (N + 1) ((PowerSeries.mk fun k => if k = 0 then 0 else c k) * E) at hstep
      rw [coeff_mul_eq_sum_range] at hstep
      have hset : Finset.range (N + 2) = insert 0 (Finset.Icc 1 (N + 1)) := by
        ext j; simp [Finset.mem_range, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)] at hstep
      have hzero : PowerSeries.coeff 0 (PowerSeries.mk fun k => if k = 0 then (0 : ℚ) else c k) *
          PowerSeries.coeff (N + 1 - 0) E = 0 := by simp
      rw [hzero, zero_add] at hstep
      have hsum : (∑ x ∈ Finset.Icc 1 (N + 1),
          PowerSeries.coeff x (PowerSeries.mk fun k => if k = 0 then (0 : ℚ) else c k) *
            PowerSeries.coeff (N + 1 - x) E) =
          ∑ j ∈ Finset.Icc 1 (N + 1), c j * odeRatCoeff c (N + 1 - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj0 : j ≠ 0 := by omega
        rw [PowerSeries.coeff_mk, ite_eq_right hj0]
        change c j * E.coeff (N + 1 - j) = _
        rw [ih (N + 1 - j) (by omega)]
      rw [hsum] at hstep
      rw [odeRatCoeff_succ]
      have hne : ((N + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      exact (eq_div_iff hne).mpr hstep
    · exact ih n (Nat.lt_succ_iff.mp hlt)

private theorem toRatPowerSeries_injective : Function.Injective toRatPowerSeries :=
  PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective

theorem toRatPowerSeries_coeff (A : PowerSeries ℤ) (n : ℕ) :
    (toRatPowerSeries A).coeff n = (A.coeff n : ℚ) := rfl

theorem toRatPowerSeries_constantCoeff (A : PowerSeries ℤ) :
    PowerSeries.constantCoeff (toRatPowerSeries A) = ((PowerSeries.constantCoeff A : ℤ) : ℚ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply (toRatPowerSeries A),
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply A]
  rfl

theorem toRatPowerSeries_eulerTheta (A : PowerSeries ℤ) :
    eulerTheta (toRatPowerSeries A) = toRatPowerSeries (eulerTheta A) := by
  ext n
  change (eulerTheta (toRatPowerSeries A)).coeff n = ((eulerTheta A).coeff n : ℚ)
  rw [eulerTheta_coeff, toRatPowerSeries_coeff, eulerTheta_coeff, Int.cast_mul, Int.cast_natCast]

/-- `ℤ` corollary: any `A : PowerSeries ℤ` with constant term `1` whose rational lift satisfies
the `eulerTheta` ODE has `(A.coeff n : ℚ) = odeRatCoeff c n`. -/
theorem toRatPowerSeries_coeff_eq_odeRatCoeff (c : ℕ → ℚ) (A : PowerSeries ℤ)
    (h0 : PowerSeries.constantCoeff A = 1)
    (hode : eulerTheta (toRatPowerSeries A) =
      (PowerSeries.mk fun n => if n = 0 then 0 else c n) * toRatPowerSeries A)
    (n : ℕ) :
    (A.coeff n : ℚ) = odeRatCoeff c n := by
  have h0_rat : PowerSeries.constantCoeff (toRatPowerSeries A) = 1 := by
    rw [toRatPowerSeries_constantCoeff, h0, Int.cast_one]
  exact coeff_eq_odeRatCoeff_of_eulerTheta c (toRatPowerSeries A) h0_rat hode n

theorem coeff_eq_int_of_eulerTheta_rat (c : ℕ → ℚ) (A : PowerSeries ℤ)
    (h0 : PowerSeries.constantCoeff A = 1)
    (hode : eulerTheta (toRatPowerSeries A) =
      (PowerSeries.mk fun n => if n = 0 then 0 else c n) * toRatPowerSeries A)
    {n : ℕ} {v : ℤ} (hv : odeRatCoeff c n = (v : ℚ)) :
    A.coeff n = v :=
  Int.cast_injective ((toRatPowerSeries_coeff_eq_odeRatCoeff c A h0 hode n).trans hv)

/-- Pure `ℤ` ODE corollary: if `eulerTheta A = C_c * A` holds directly in `PowerSeries ℤ`,
then `(A.coeff n : ℚ) = odeRatCoeff (fun k => (c k : ℚ)) n` and `Int.cast_injective` recovers `A.coeff n`. -/
theorem int_coeff_eq_of_eulerTheta (c : ℕ → ℤ) (A : PowerSeries ℤ)
    (h0 : PowerSeries.constantCoeff A = 1)
    (hode : eulerTheta A = (PowerSeries.mk fun n => if n = 0 then 0 else c n) * A) :
    (∀ n : ℕ, (A.coeff n : ℚ) = odeRatCoeff (fun k => (c k : ℚ)) n) ∧
      (∀ n : ℕ, ∀ v : ℤ, odeRatCoeff (fun k => (c k : ℚ)) n = (v : ℚ) → A.coeff n = v) := by
  have hode_rat : eulerTheta (toRatPowerSeries A) =
      (PowerSeries.mk fun n => if n = 0 then 0 else (c n : ℚ)) * toRatPowerSeries A := by
    rw [toRatPowerSeries_eulerTheta, hode, map_mul]
    congr 1
    ext n
    rw [toRatPowerSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs <;> simp
  exact ⟨toRatPowerSeries_coeff_eq_odeRatCoeff _ A h0 hode_rat,
    fun _ _ hv => coeff_eq_int_of_eulerTheta_rat _ A h0 hode_rat hv⟩

/-! ### 2. Computable Square-Logarithm Recursion (`OEIS A162552`) -/

/-- Kernel-reducible bounded square-root search (`∃ r ≤ k, r * r = n`). -/
def hasSqRootLe (n : ℕ) : ℕ → Bool
  | 0 => decide (0 * 0 = n)
  | r + 1 => decide ((r + 1) * (r + 1) = n) || hasSqRootLe n r

theorem hasSqRootLe_iff (n k : ℕ) : hasSqRootLe n k = true ↔ ∃ r ≤ k, r * r = n := by
  induction k with
  | zero => simp [hasSqRootLe]
  | succ k ih =>
    simp only [hasSqRootLe, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨r, hr, hsq⟩)
      · exact ⟨k + 1, le_refl _, h⟩
      · exact ⟨r, by omega, hsq⟩
    · rintro ⟨r, hr, hsq⟩
      rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · exact Or.inl hsq
      · exact Or.inr ⟨r, Nat.lt_succ_iff.mp hlt, hsq⟩

/-- Computable square indicator (`1` on `0, 1, 4, 9, ...`, `0` otherwise). -/
def isNatSq (n : ℕ) : ℤ :=
  if hasSqRootLe n n then 1 else 0

theorem isNatSq_eq_sqrt_ite (d : ℕ) :
    isNatSq d = (if Nat.sqrt d * Nat.sqrt d = d then 1 else 0) := by
  unfold isNatSq
  by_cases h : Nat.sqrt d * Nat.sqrt d = d
  · have htr : hasSqRootLe d d = true :=
      (hasSqRootLe_iff d d).mpr ⟨Nat.sqrt d, Nat.sqrt_le_self d, h⟩
    rw [htr, ite_eq_left rfl, ite_eq_left h]
  · have hfls : ¬(hasSqRootLe d d = true) := by
      intro htr
      rcases (hasSqRootLe_iff d d).mp htr with ⟨r, _, rfl⟩
      rw [Nat.sqrt_eq] at h
      exact h rfl
    rw [ite_eq_right hfls, ite_eq_right h]

/-- Memoized prefix table `[0, c_1, ..., c_n]` for `OEIS A162552`. -/
def sqLogTable : ℕ → List ℤ
  | 0 => [0]
  | n + 1 =>
    let tbl := sqLogTable n
    let next := ((n + 1 : ℕ) : ℤ) * isNatSq (n + 1) -
      ∑ i ∈ Finset.Icc 1 n, listGetOr tbl i 0 * isNatSq (n + 1 - i)
    tbl ++ [next]

/-- Computable integer recursion matching `OEIS A162552` (the coefficients of
`(x S_sq'(x)) / S_sq(x)` for `S_sq(x) = ∑_{m ≥ 0} x^(m^2)`, equivalently
`log S_sq(x) = ∑_{n ≥ 1} A162552(n) x^n / n`). -/
def sqLogCoeff (n : ℕ) : ℤ :=
  listGetOr (sqLogTable n) n 0

theorem sqLogTable_length (n : ℕ) : (sqLogTable n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sqLogTable, ih]

theorem sqLogTable_get_of_le {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    listGetOr (sqLogTable n) k 0 = listGetOr (sqLogTable m) k 0 := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hk : k < (sqLogTable n).length := by
        rw [sqLogTable_length]; omega
      dsimp only [sqLogTable]
      rw [listGetOr_append_left _ _ hk, ih hmn']

@[simp]
theorem sqLogCoeff_zero : sqLogCoeff 0 = 0 := rfl

theorem sqLogCoeff_of_pos {n : ℕ} (hn : 1 ≤ n) :
    sqLogCoeff n =
      (n : ℤ) * isNatSq n - ∑ i ∈ Finset.Icc 1 (n - 1), sqLogCoeff i * isNatSq (n - i) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold sqLogCoeff
    dsimp only [sqLogTable]
    rw [listGetOr_append_singleton _ _ _ (sqLogTable_length m), Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ m := (Finset.mem_Icc.mp hi).2
    rw [sqLogTable_get_of_le (le_refl _) hi_le]

theorem unitLogDerivCoeff_rec (f : PowerSeries ℤ) (hf : PowerSeries.constantCoeff f = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    unitLogDerivCoeff f n =
      (n : ℤ) * f.coeff n - ∑ i ∈ Finset.Icc 1 (n - 1), unitLogDerivCoeff f i * f.coeff (n - i) := by
  set g : PowerSeries ℤ := eulerTheta f * PowerSeries.invOfUnit f 1
  have hg0 : PowerSeries.coeff 0 g = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    have he0 : PowerSeries.constantCoeff (eulerTheta f) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simpa using eulerTheta_coeff f 0
    rw [he0, zero_mul]
  have hf_unit : PowerSeries.constantCoeff f = ↑(1 : ℤˣ) := by simpa using hf
  have hgf : g * f = eulerTheta f := by
    dsimp only [g]
    rw [mul_assoc, PowerSeries.invOfUnit_mul f 1 hf_unit, mul_one]
  have hstep := congrArg (fun s : PowerSeries ℤ => PowerSeries.coeff n s) hgf
  have hrhs : PowerSeries.coeff n (eulerTheta f) = (n : ℤ) * f.coeff n := by
    rw [eulerTheta_coeff, mul_comm]
  rw [hrhs, coeff_mul_eq_sum_range] at hstep
  have hset : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
    ext i; simp [Finset.mem_range, Finset.mem_Icc]; omega
  have h0_not : (0 : ℕ) ∉ insert n (Finset.Icc 1 (n - 1)) := by
    simp [Finset.mem_Icc]; omega
  have hn_not : n ∉ Finset.Icc 1 (n - 1) := by
    simp [Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert h0_not, Finset.sum_insert hn_not] at hstep
  have hf0 : PowerSeries.coeff 0 f = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  rw [hg0, zero_mul, zero_add, Nat.sub_self, hf0, mul_one] at hstep
  exact eq_sub_of_add_eq hstep

theorem unitLogDerivCoeff_squaresSeries_eq_sqLogCoeff_upto (N : ℕ)
    (hsq : ∀ d ≤ N, squaresSeries.coeff d = (if Nat.sqrt d * Nat.sqrt d = d then 1 else 0)) :
    ∀ n ∈ Finset.Icc 1 N, unitLogDerivCoeff squaresSeries n = sqLogCoeff n := by
  have hf0 : PowerSeries.constantCoeff squaresSeries = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (hsq 0 (Nat.zero_le N)).trans (by decide)
  suffices hall : ∀ M n, n ≤ M → M ≤ N → 1 ≤ n →
      unitLogDerivCoeff squaresSeries n = sqLogCoeff n from
    fun n hn => hall n n (le_refl n) (Finset.mem_Icc.mp hn).2 (Finset.mem_Icc.mp hn).1
  intro M
  induction M with
  | zero => intro n hn _ hn1; omega
  | succ M ih =>
    intro n hn hMN hn1
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · rw [unitLogDerivCoeff_rec squaresSeries hf0 hn1, sqLogCoeff_of_pos hn1, hsq (M + 1) hMN]
      simp only [isNatSq_eq_sqrt_ite]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_mem : 1 ≤ i ∧ i ≤ M := by
        simpa [Finset.mem_Icc] using hi
      rw [ih i hi_mem.2 (by omega) hi_mem.1, hsq (M + 1 - i) (by omega)]
    · exact ih n (Nat.lt_succ_iff.mp hlt) (by omega) hn1

/-- On `1..8`, `unitLogDerivCoeff squaresSeries` agrees with computable `sqLogCoeff` (`OEIS A162552`). -/
theorem unitLogDerivCoeff_squaresSeries_eq_sqLogCoeff
    (hsq : ∀ d ≤ 8, squaresSeries.coeff d = (if Nat.sqrt d * Nat.sqrt d = d then 1 else 0)) :
    ∀ n ∈ Finset.Icc 1 8, unitLogDerivCoeff squaresSeries n = sqLogCoeff n :=
  unitLogDerivCoeff_squaresSeries_eq_sqLogCoeff_upto 8 hsq

/-! ### 3. Kernel-Checked OEIS Prefix Values & `hanna_cluster_initial_values_of_ode` -/

/-- Kernel-reducible fuel-bounded `p`-adic valuation helper (`n ≤ fuel`). -/
def valNatAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n + 1 =>
    if (n + 1) % p = 0 then 1 + valNatAux p fuel ((n + 1) / p) else 0

/-- Kernel-reducible `p`-adic valuation agreeing with `n.factorization p` for prime `p`. -/
def valNat (p n : ℕ) : ℕ :=
  valNatAux p n n

theorem factorization_eq_valNatAux {p : ℕ} (hp : p.Prime) :
    ∀ fuel n : ℕ, n ≤ fuel → n.factorization p = valNatAux p fuel n
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0; simp [valNatAux]
  | _ + 1, 0, _ => by simp [valNatAux]
  | fuel + 1, m + 1, hm => by
    dsimp only [valNatAux]
    by_cases hmod : (m + 1) % p = 0
    · rw [ite_eq_left hmod]
      have hdvd : p ∣ (m + 1) := Nat.dvd_of_mod_eq_zero hmod
      set q := (m + 1) / p
      have hmul : p * q = m + 1 := Nat.mul_div_cancel' hdvd
      have hq_lt : q < m + 1 := Nat.div_lt_self (Nat.succ_pos m) hp.one_lt
      have hq_ne : q ≠ 0 := by
        intro hq0; rw [hq0, mul_zero] at hmul; omega
      rw [← hmul, Nat.factorization_mul hp.ne_zero hq_ne, Finsupp.add_apply,
        hp.factorization_self, factorization_eq_valNatAux hp fuel q (by omega)]
    · rw [ite_eq_right hmod]
      exact Nat.factorization_eq_zero_of_not_dvd fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)

theorem factorization_eq_valNat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorization p = valNat p n :=
  factorization_eq_valNatAux hp n n (le_refl n)

theorem a006519_eq_pow_valNat (n : ℕ) : a006519 n = 2 ^ valNat 2 n := by
  unfold a006519; rw [factorization_eq_valNat Nat.prime_two]

theorem a038500_eq_pow_valNat (n : ℕ) : a038500 n = 3 ^ valNat 3 n := by
  unfold a038500; rw [factorization_eq_valNat Nat.prime_three]

theorem commonFactorFExp_eq_valNat (k : ℕ) :
    commonFactorFExp k = 4 * (3 * 2 ^ valNat 2 k - 1) := by
  unfold commonFactorFExp; rw [factorization_eq_valNat Nat.prime_two]

theorem intCast_finset_sum (s : Finset ℕ) (f : ℕ → ℤ) :
    ((∑ x ∈ s, f x : ℤ) : ℚ) = ∑ x ∈ s, (f x : ℚ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Int.cast_add, Finset.sum_insert ha, ih]

theorem odeRatCoeff_eq_of_int_table (c : ℕ → ℤ) (vals : List ℤ) (N : ℕ)
    (h0 : listGetOr vals 0 0 = 1)
    (hstep : ∀ n ∈ Finset.range N,
      ((n + 1 : ℕ) : ℤ) * listGetOr vals (n + 1) 0 =
        ∑ j ∈ Finset.Icc 1 (n + 1), c j * listGetOr vals (n + 1 - j) 0) :
    ∀ k ≤ N, odeRatCoeff (fun m => (c m : ℚ)) k = ((listGetOr vals k 0 : ℤ) : ℚ) := by
  suffices hall : ∀ M k, k ≤ M → M ≤ N →
      odeRatCoeff (fun m => (c m : ℚ)) k = ((listGetOr vals k 0 : ℤ) : ℚ) from
    fun k hk => hall k k (le_refl k) hk
  intro M
  induction M with
  | zero =>
    intro k hk _; have hk0 : k = 0 := by omega
    subst hk0; rw [odeRatCoeff_zero, h0, Int.cast_one]
  | succ M ih =>
    intro k hk hMN
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rw [odeRatCoeff_succ]
      have hsum : (∑ j ∈ Finset.Icc 1 (M + 1),
          (c j : ℚ) * odeRatCoeff (fun m => (c m : ℚ)) (M + 1 - j)) =
          ((M + 1 : ℕ) : ℚ) * ((listGetOr vals (M + 1) 0 : ℤ) : ℚ) := by
        have hcong : (∑ j ∈ Finset.Icc 1 (M + 1),
            (c j : ℚ) * odeRatCoeff (fun m => (c m : ℚ)) (M + 1 - j)) =
            ∑ j ∈ Finset.Icc 1 (M + 1),
              ((c j * listGetOr vals (M + 1 - j) 0 : ℤ) : ℚ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [ih (M + 1 - j) (by omega) (by omega), Int.cast_mul]
        rw [hcong, ← intCast_finset_sum, ← hstep M (Finset.mem_range.mpr (by omega)),
          Int.cast_mul, Int.cast_natCast]
      have hne : ((M + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
      rw [hsum, mul_div_cancel_left₀ _ hne]
    · exact ih k (Nat.lt_succ_iff.mp hlt) (by omega)

theorem eval_int_table_entry {vals : List ℤ} {d : ℕ → ℚ} {N : ℕ}
    (htbl : ∀ m ≤ N, odeRatCoeff d m = ((listGetOr vals m 0 : ℤ) : ℚ))
    (k : ℕ) (v : ℤ) {q : ℚ} (hk : k ≤ N) (hget : listGetOr vals k 0 = v) (hq : (v : ℚ) = q) :
    odeRatCoeff d k = q := by
  rw [htbl k hk, hget, hq]

def hannaLogCoeffFast (n : ℕ) : ℤ := a002129 n * (2 * ((2 ^ valNat 2 n : ℕ) : ℤ))
def hannaA161800Prefix : List ℤ := [1, 2, 0, 0, -6, -16, 0, 0, -8, 18, 0, 0, 112, 176]

theorem hannaA161800Prefix_ode_check :
    listGetOr hannaA161800Prefix 0 0 = 1 ∧
      ∀ n ∈ Finset.range 13,
        ((n + 1 : ℕ) : ℤ) * listGetOr hannaA161800Prefix (n + 1) 0 =
          ∑ j ∈ Finset.Icc 1 (n + 1),
            hannaLogCoeffFast j * listGetOr hannaA161800Prefix (n + 1 - j) 0 := by decide

/-- All 14 initial values (`0..13`) of `odeRatCoeff` for `OEIS A161800`. -/
theorem odeRatCoeff_hannaA161800_values :
    let c := fun n : ℕ => (hannaLogCoeff n : ℚ)
    odeRatCoeff c 0 = 1 ∧ odeRatCoeff c 1 = 2 ∧ odeRatCoeff c 2 = 0 ∧ odeRatCoeff c 3 = 0 ∧
      odeRatCoeff c 4 = -6 ∧ odeRatCoeff c 5 = -16 ∧ odeRatCoeff c 6 = 0 ∧ odeRatCoeff c 7 = 0 ∧
      odeRatCoeff c 8 = -8 ∧ odeRatCoeff c 9 = 18 ∧ odeRatCoeff c 10 = 0 ∧ odeRatCoeff c 11 = 0 ∧
      odeRatCoeff c 12 = 112 ∧ odeRatCoeff c 13 = 176 := by
  dsimp only
  have hfun : (fun n : ℕ => (hannaLogCoeff n : ℚ)) = fun n => (hannaLogCoeffFast n : ℚ) := by
    ext n; simp [hannaLogCoeff, hannaLogCoeffFast, a006519_eq_pow_valNat]
  rw [hfun]
  have htbl := odeRatCoeff_eq_of_int_table hannaLogCoeffFast hannaA161800Prefix 13
    hannaA161800Prefix_ode_check.1 hannaA161800Prefix_ode_check.2
  exact ⟨eval_int_table_entry htbl 0 1 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 1 2 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 2 0 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 3 0 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 4 (-6) (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 5 (-16) (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 6 0 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 7 0 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 8 (-8) (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 9 18 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 10 0 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 11 0 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 12 112 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 13 176 (by omega) rfl (by norm_num)⟩

def hanna161803LogCoeffFast (n : ℕ) : ℤ := sqLogCoeff n * (2 * ((2 ^ valNat 2 n : ℕ) : ℤ))
def hannaA161803Prefix : List ℤ := [1, 2, 0, -2, 6, 12, 0, -8]

theorem hannaA161803Prefix_ode_check :
    listGetOr hannaA161803Prefix 0 0 = 1 ∧
      ∀ n ∈ Finset.range 7,
        ((n + 1 : ℕ) : ℤ) * listGetOr hannaA161803Prefix (n + 1) 0 =
          ∑ j ∈ Finset.Icc 1 (n + 1),
            hanna161803LogCoeffFast j * listGetOr hannaA161803Prefix (n + 1 - j) 0 := by decide

/-- All 8 initial values (`0..7`) of `odeRatCoeff` for `OEIS A161803` via `squaresSeries`. -/
theorem odeRatCoeff_hannaA161803_values
    (hsq : ∀ d ≤ 8, squaresSeries.coeff d = (if Nat.sqrt d * Nat.sqrt d = d then 1 else 0)) :
    let c := fun n : ℕ => (unitLogDerivCoeff squaresSeries n * (2 * (a006519 n : ℤ)) : ℚ)
    odeRatCoeff c 0 = 1 ∧ odeRatCoeff c 1 = 2 ∧ odeRatCoeff c 2 = 0 ∧ odeRatCoeff c 3 = -2 ∧
      odeRatCoeff c 4 = 6 ∧ odeRatCoeff c 5 = 12 ∧ odeRatCoeff c 6 = 0 ∧ odeRatCoeff c 7 = -8 := by
  dsimp only
  have hlog := unitLogDerivCoeff_squaresSeries_eq_sqLogCoeff hsq
  have htbl := odeRatCoeff_eq_of_int_table hanna161803LogCoeffFast hannaA161803Prefix 7
    hannaA161803Prefix_ode_check.1 hannaA161803Prefix_ode_check.2
  have hcongr : ∀ k ≤ 7,
      odeRatCoeff (fun n : ℕ => (unitLogDerivCoeff squaresSeries n * (2 * (a006519 n : ℤ)) : ℚ)) k =
        ((listGetOr hannaA161803Prefix k 0 : ℤ) : ℚ) := by
    intro k hk
    refine (odeRatCoeff_congr fun j hj => ?_).trans (htbl k hk)
    have hj_mem : 1 ≤ j ∧ j ≤ k := Finset.mem_Icc.mp hj
    have hj8 : j ∈ Finset.Icc 1 8 := Finset.mem_Icc.mpr ⟨hj_mem.1, by omega⟩
    simp [hanna161803LogCoeffFast, hlog j hj8, a006519_eq_pow_valNat]
  exact ⟨eval_int_table_entry hcongr 0 1 (by omega) rfl (by norm_num),
    eval_int_table_entry hcongr 1 2 (by omega) rfl (by norm_num),
    eval_int_table_entry hcongr 2 0 (by omega) rfl (by norm_num),
    eval_int_table_entry hcongr 3 (-2) (by omega) rfl (by norm_num),
    eval_int_table_entry hcongr 4 6 (by omega) rfl (by norm_num),
    eval_int_table_entry hcongr 5 12 (by omega) rfl (by norm_num),
    eval_int_table_entry hcongr 6 0 (by omega) rfl (by norm_num),
    eval_int_table_entry hcongr 7 (-8) (by omega) rfl (by norm_num)⟩

def hanna161804LogCoeffFast (n : ℕ) : ℤ := a002129 n * (3 * ((3 ^ valNat 3 n : ℕ) : ℤ))
def hannaA161804Prefix : List ℤ := [1, 3, 3, 12, 30, 27]

theorem hannaA161804Prefix_ode_check :
    listGetOr hannaA161804Prefix 0 0 = 1 ∧
      ∀ n ∈ Finset.range 5,
        ((n + 1 : ℕ) : ℤ) * listGetOr hannaA161804Prefix (n + 1) 0 =
          ∑ j ∈ Finset.Icc 1 (n + 1),
            hanna161804LogCoeffFast j * listGetOr hannaA161804Prefix (n + 1 - j) 0 := by decide

/-- All 6 initial values (`0..5`) of `odeRatCoeff` for `OEIS A161804`. -/
theorem odeRatCoeff_hannaA161804_values :
    let c := fun n : ℕ => (a002129 n * (3 * (a038500 n : ℤ)) : ℚ)
    odeRatCoeff c 0 = 1 ∧ odeRatCoeff c 1 = 3 ∧ odeRatCoeff c 2 = 3 ∧
      odeRatCoeff c 3 = 12 ∧ odeRatCoeff c 4 = 30 ∧ odeRatCoeff c 5 = 27 := by
  dsimp only
  have hfun : (fun n : ℕ => (a002129 n * (3 * (a038500 n : ℤ)) : ℚ)) =
      fun n => (hanna161804LogCoeffFast n : ℚ) := by
    ext n; simp [hanna161804LogCoeffFast, a038500_eq_pow_valNat]
  rw [hfun]
  have htbl := odeRatCoeff_eq_of_int_table hanna161804LogCoeffFast hannaA161804Prefix 5
    hannaA161804Prefix_ode_check.1 hannaA161804Prefix_ode_check.2
  exact ⟨eval_int_table_entry htbl 0 1 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 1 3 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 2 3 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 3 12 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 4 30 (by omega) rfl (by norm_num),
    eval_int_table_entry htbl 5 27 (by omega) rfl (by norm_num)⟩

/-- Discharges the `OEIS A161800` (`0..13`) prefix block from its ODE characterization. -/
theorem hanna_a161800_initial_values_of_ode
    (h0 : PowerSeries.constantCoeff hannaSeries = 1)
    (hode : eulerTheta (toRatPowerSeries hannaSeries) =
      (PowerSeries.mk fun n => if n = 0 then 0 else (hannaLogCoeff n : ℚ)) *
        toRatPowerSeries hannaSeries) :
    a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 0 ∧ a 3 = 0 ∧
      a 4 = -6 ∧ a 5 = -16 ∧ a 6 = 0 ∧ a 7 = 0 ∧
      a 8 = -8 ∧ a 9 = 18 ∧ a 10 = 0 ∧ a 11 = 0 ∧
      a 12 = 112 ∧ a 13 = 176 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ :=
    odeRatCoeff_hannaA161800_values
  have mk := fun {n : ℕ} {v : ℤ} (hv : odeRatCoeff _ n = (v : ℚ)) =>
    coeff_eq_int_of_eulerTheta_rat _ hannaSeries h0 hode hv
  exact ⟨mk (by rw [v0]; norm_num), mk (by rw [v1]; norm_num), mk (by rw [v2]; norm_num),
    mk (by rw [v3]; norm_num), mk (by rw [v4]; norm_num), mk (by rw [v5]; norm_num),
    mk (by rw [v6]; norm_num), mk (by rw [v7]; norm_num), mk (by rw [v8]; norm_num),
    mk (by rw [v9]; norm_num), mk (by rw [v10]; norm_num), mk (by rw [v11]; norm_num),
    mk (by rw [v12]; norm_num), mk (by rw [v13]; norm_num)⟩

/-- Discharges the `OEIS A161803` (`0..7`) prefix block from its ODE characterization. -/
theorem hanna_a161803_initial_values_of_ode
    (h0 : PowerSeries.constantCoeff hannaA161803Series = 1)
    (hode : eulerTheta (toRatPowerSeries hannaA161803Series) =
      (PowerSeries.mk fun n =>
        if n = 0 then 0 else (unitLogDerivCoeff squaresSeries n * (2 * (a006519 n : ℤ)) : ℚ)) *
        toRatPowerSeries hannaA161803Series)
    (hsq : ∀ d ≤ 8, squaresSeries.coeff d = (if Nat.sqrt d * Nat.sqrt d = d then 1 else 0)) :
    a161803 0 = 1 ∧ a161803 1 = 2 ∧ a161803 2 = 0 ∧ a161803 3 = -2 ∧
      a161803 4 = 6 ∧ a161803 5 = 12 ∧ a161803 6 = 0 ∧ a161803 7 = -8 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := odeRatCoeff_hannaA161803_values hsq
  have mk := fun {n : ℕ} {v : ℤ} (hv : odeRatCoeff _ n = (v : ℚ)) =>
    coeff_eq_int_of_eulerTheta_rat _ hannaA161803Series h0 hode hv
  exact ⟨mk (by rw [v0]; norm_num), mk (by rw [v1]; norm_num), mk (by rw [v2]; norm_num),
    mk (by rw [v3]; norm_num), mk (by rw [v4]; norm_num), mk (by rw [v5]; norm_num),
    mk (by rw [v6]; norm_num), mk (by rw [v7]; norm_num)⟩

/-- Standalone witness `a161803 3 = -2` for Theorem 9 (`hanna_a161803_quadrasections`). -/
theorem a161803_three_of_ode
    (h0 : PowerSeries.constantCoeff hannaA161803Series = 1)
    (hode : eulerTheta (toRatPowerSeries hannaA161803Series) =
      (PowerSeries.mk fun n =>
        if n = 0 then 0 else (unitLogDerivCoeff squaresSeries n * (2 * (a006519 n : ℤ)) : ℚ)) *
        toRatPowerSeries hannaA161803Series)
    (hsq : ∀ d ≤ 8, squaresSeries.coeff d = (if Nat.sqrt d * Nat.sqrt d = d then 1 else 0)) :
    a161803 3 = -2 :=
  (hanna_a161803_initial_values_of_ode h0 hode hsq).2.2.2.1

/-- Discharges the `OEIS A161804` (`0..5`) prefix block from its ODE characterization. -/
theorem hanna_a161804_initial_values_of_ode
    (h0 : PowerSeries.constantCoeff hannaA161804Series = 1)
    (hode : eulerTheta (toRatPowerSeries hannaA161804Series) =
      (PowerSeries.mk fun n => if n = 0 then 0 else (a002129 n * (3 * (a038500 n : ℤ)) : ℚ)) *
        toRatPowerSeries hannaA161804Series) :
    a161804 0 = 1 ∧ a161804 1 = 3 ∧ a161804 2 = 3 ∧
      a161804 3 = 12 ∧ a161804 4 = 30 ∧ a161804 5 = 27 := by
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := odeRatCoeff_hannaA161804_values
  have mk := fun {n : ℕ} {v : ℤ} (hv : odeRatCoeff _ n = (v : ℚ)) =>
    coeff_eq_int_of_eulerTheta_rat _ hannaA161804Series h0 hode hv
  exact ⟨mk (by rw [v0]; norm_num), mk (by rw [v1]; norm_num), mk (by rw [v2]; norm_num),
    mk (by rw [v3]; norm_num), mk (by rw [v4]; norm_num), mk (by rw [v5]; norm_num)⟩

/-- Ready-to-apply helper discharging Theorem 14 (`hanna_cluster_initial_values`) directly from
the `eulerTheta` ODE characterizations of `hannaSeries`, `hannaA161803Series`, and
`hannaA161804Series` plus the degree-`8` square-series prefix. -/
theorem hanna_cluster_initial_values_of_ode
    (hA0 : PowerSeries.constantCoeff hannaSeries = 1)
    (hA_ode : eulerTheta (toRatPowerSeries hannaSeries) =
      (PowerSeries.mk fun n => if n = 0 then 0 else (hannaLogCoeff n : ℚ)) *
        toRatPowerSeries hannaSeries)
    (h803_0 : PowerSeries.constantCoeff hannaA161803Series = 1)
    (h803_ode : eulerTheta (toRatPowerSeries hannaA161803Series) =
      (PowerSeries.mk fun n =>
        if n = 0 then 0 else (unitLogDerivCoeff squaresSeries n * (2 * (a006519 n : ℤ)) : ℚ)) *
        toRatPowerSeries hannaA161803Series)
    (hsq : ∀ d ≤ 8, squaresSeries.coeff d = (if Nat.sqrt d * Nat.sqrt d = d then 1 else 0))
    (h804_0 : PowerSeries.constantCoeff hannaA161804Series = 1)
    (h804_ode : eulerTheta (toRatPowerSeries hannaA161804Series) =
      (PowerSeries.mk fun n => if n = 0 then 0 else (a002129 n * (3 * (a038500 n : ℤ)) : ℚ)) *
        toRatPowerSeries hannaA161804Series) :
    (a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 0 ∧ a 3 = 0 ∧
      a 4 = -6 ∧ a 5 = -16 ∧ a 6 = 0 ∧ a 7 = 0 ∧
      a 8 = -8 ∧ a 9 = 18 ∧ a 10 = 0 ∧ a 11 = 0 ∧
      a 12 = 112 ∧ a 13 = 176) ∧
    (a161803 0 = 1 ∧ a161803 1 = 2 ∧ a161803 2 = 0 ∧ a161803 3 = -2 ∧
      a161803 4 = 6 ∧ a161803 5 = 12 ∧ a161803 6 = 0 ∧ a161803 7 = -8) ∧
    (a161804 0 = 1 ∧ a161804 1 = 3 ∧ a161804 2 = 3 ∧
      a161804 3 = 12 ∧ a161804 4 = 30 ∧ a161804 5 = 27) :=
  ⟨hanna_a161800_initial_values_of_ode hA0 hA_ode,
    hanna_a161803_initial_values_of_ode h803_0 h803_ode hsq,
    hanna_a161804_initial_values_of_ode h804_0 h804_ode⟩

/-! ### 4. Kernel-Checked Arithmetic & Non-Truncation Sanity Locks -/

/-- `OEIS A002129` audit lock on `1..8`. -/
theorem audit_a002129_values :
    a002129 1 = 1 ∧ a002129 2 = -1 ∧ a002129 3 = 4 ∧ a002129 4 = -5 ∧
      a002129 5 = 6 ∧ a002129 6 = -4 ∧ a002129 7 = 8 ∧ a002129 8 = -13 := by decide

/-- `OEIS A006519` audit lock on `1..8`. -/
theorem audit_a006519_values :
    a006519 1 = 1 ∧ a006519 2 = 2 ∧ a006519 3 = 1 ∧ a006519 4 = 4 ∧
      a006519 5 = 1 ∧ a006519 6 = 2 ∧ a006519 7 = 1 ∧ a006519 8 = 8 := by
  simp only [a006519_eq_pow_valNat]; decide

/-- `OEIS A038500` audit lock on `1..9`. -/
theorem audit_a038500_values :
    a038500 1 = 1 ∧ a038500 2 = 1 ∧ a038500 3 = 3 ∧
      a038500 4 = 1 ∧ a038500 5 = 1 ∧ a038500 6 = 3 ∧
      a038500 7 = 1 ∧ a038500 8 = 1 ∧ a038500 9 = 9 := by
  simp only [a038500_eq_pow_valNat]; decide

/-- `commonFactorFExp` positivity and concrete values on `1..16`. -/
theorem audit_commonFactorFExp_values :
    (∀ k ∈ Finset.Icc 1 16, 0 < commonFactorFExp k) ∧
      commonFactorFExp 1 = 8 ∧ commonFactorFExp 2 = 20 ∧
      commonFactorFExp 3 = 8 ∧ commonFactorFExp 4 = 44 ∧
      commonFactorFExp 8 = 92 := by
  simp only [commonFactorFExp_eq_valNat]; decide

/-- Universal positivity of `commonFactorFExp k` for all `k : ℕ` (non-truncation guard). -/
theorem commonFactorFExp_pos (k : ℕ) : 0 < commonFactorFExp k := by
  have hpow : 1 ≤ 2 ^ (k.factorization 2) := Nat.one_le_pow _ _ (by decide)
  unfold commonFactorFExp
  omega

/-- `oblongExp` concrete value audit on `-4..4`. -/
theorem audit_oblongExp_values :
    oblongExp (-4) = 12 ∧ oblongExp (-3) = 6 ∧ oblongExp (-2) = 2 ∧ oblongExp (-1) = 0 ∧
      oblongExp 0 = 0 ∧ oblongExp 1 = 2 ∧ oblongExp 2 = 6 ∧ oblongExp 3 = 12 ∧
      oblongExp 4 = 20 := by decide

/-- Universal non-truncation of `oblongExp m` for all `m : ℤ`. -/
private theorem natCast_oblongExp (m : ℤ) : (oblongExp m : ℤ) = m * (m + 1) := by
  rcases le_or_gt 0 m with hm | hm
  · exact Int.toNat_of_nonneg (mul_nonneg hm (by omega))
  · exact Int.toNat_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))

/-- `isNatSq` (`0..10`) and `sqLogCoeff` (`OEIS A162552`, `1..8`) audit locks. -/
theorem audit_isNatSq_and_sqLogCoeff_values :
    (∀ n ≤ 10, isNatSq n = if n = 0 ∨ n = 1 ∨ n = 4 ∨ n = 9 then 1 else 0) ∧
      sqLogCoeff 1 = 1 ∧ sqLogCoeff 2 = -1 ∧ sqLogCoeff 3 = 1 ∧ sqLogCoeff 4 = 3 ∧
      sqLogCoeff 5 = -4 ∧ sqLogCoeff 6 = 5 ∧ sqLogCoeff 7 = -6 ∧ sqLogCoeff 8 = 3 := by decide

end OeisA161800
