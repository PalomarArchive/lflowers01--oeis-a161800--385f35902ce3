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

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.Rat

/-!
# Shared Definitions: Paul D. Hanna's `p`-Adic Divisor-Exponential Conjectures (OEIS A161800-A161804)

*Primary sources and attribution:*
* Paul D. Hanna, [OEIS A161800](https://oeis.org/A161800) (Jul 19, 2009; `revision = 2`,
  `2012-03-30`, `[The above statements are conjectures needing proof.]`), recording the defining
  series and two conjectures (modulo-4 vanishing and quadrasection theta ratio, with no earlier
  proof identified in our prior-art search), referencing quadrasection sequences
  [OEIS A161801](https://oeis.org/A161801) (`Q_0`), [OEIS A161802](https://oeis.org/A161802)
  (`Q_1`), and target theta ratio [OEIS A127392](https://oeis.org/A127392).
* Paul D. Hanna, [OEIS A161803](https://oeis.org/A161803) (Jul 19, 2009; `revision = 2`,
  `2012-03-30`), recording the defining series and initial data obtained by replacing `A002129`
  with [OEIS A162552](https://oeis.org/A162552) (the coefficients of `(x S_sq'(x)) / S_sq(x)` for
  `S_sq(x) = ∑_{n ≥ 0} x^(n^2)`, equivalently `log S_sq(x) = ∑_{n ≥ 1} A162552(n) x^n / n`);
  the residue-2 vanishing `a_{161803}(4n + 2) = 0` and polynomial quadrasection syzygies among
  `R_0, R_1, R_3` are proved here.
* Paul D. Hanna, [OEIS A161804](https://oeis.org/A161804) (Jul 20, 2009; `revision = 6`,
  `2020-02-11`, `"then it appears that:"`), recording the 3-adic defining series and three
  trisection eta-quotient conjectures (with no earlier proof identified in our prior-art search)
  referencing [OEIS A132977](https://oeis.org/A132977), [OEIS A132978](https://oeis.org/A132978),
  and [OEIS A092848](https://oeis.org/A092848); the explicit `M_3` `ψ`-dissection is proved here.

*Prior-art note on classical theta, Lambert-series, and cube identities:* Jacobi's triple-product
specializations, Lambert-series divisor-sum identities, and Ramanujan's `ψ` trisection / cubic AGM
identities are classical. Prior proof-assistant formalizations cover analytic Jacobi theta functions
and triple-product specializations (`Mathlib/NumberTheory/ModularForms/JacobiTheta/`,
`facebookresearch/atlas-lean`, `raghavs1729/Research-Math`, and Isabelle AFP `Theta_Functions`),
analytic Lambert-series and divisor-sum identities (Isabelle AFP `Lambert_Series`, Eberl 2023;
release `2026-10-26`), and Jacobi's `(q; q)_∞^3` Euler-product cube identity
(`AxiomMath/RogersRamanujan`, `google-deepmind/formal-papers`, `primaryhosting/brockian-mathematics`,
`yuma-mizuno/KR-mod9-lean`, and `tomdif/RamanujanLean`), which is distinct from Ramanujan's cubic
`ψ`-norm identity `(A_0(X)^3 + X ψ(X^3)^3) ψ(X^3) = ψ(X)^4` formalized in `A161800.Theta3`. No
priority is claimed for these classical identities.
-/

@[expose] public section

namespace OeisA161800

open scoped PowerSeries.WithPiTopology

/-- `OEIS A002129(n) = ∑_{d ∣ n} (-1)^(d + 1) * d` (`n ≥ 1`). -/
def a002129 (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, if d % 2 = 1 then (d : ℤ) else -(d : ℤ)

/-- `OEIS A006519(n) = 2^(v_2(n))` (`n ≥ 1`): highest power of `2` dividing `n`. -/
def a006519 (n : ℕ) : ℕ := 2 ^ (n.factorization 2)

/-- `OEIS A038500(n) = 3^(v_3(n))` (`n ≥ 1`): highest power of `3` dividing `n`. -/
def a038500 (n : ℕ) : ℕ := 3 ^ (n.factorization 3)

/-- Coefficient-wise ring homomorphism `ℤ⟦q⟧ →+* ℚ⟦q⟧`. -/
noncomputable abbrev toRatPowerSeries : PowerSeries ℤ →+* PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ)

/-- Formal logarithmic series `L_c(q) = ∑_{n ≥ 1} (c(n) / n) q^n` in `ℚ⟦q⟧`. -/
noncomputable def ratLogSeries (c : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else c n / (n : ℚ)

/-- The `m`-th formal exponential summand `(1 / m!) * L(q)^m` in `ℚ⟦q⟧`. -/
noncomputable def ratExpTerm (L : PowerSeries ℚ) (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.C ((Nat.factorial m : ℚ)⁻¹) * L ^ m

/-- Specification that `A ∈ ℤ⟦q⟧` equals `exp(∑_{n ≥ 1} (c(n) / n) q^n)` in `ℚ⟦q⟧`. -/
def IsIntExpOfLogCoeffs (c : ℕ → ℚ) (A : PowerSeries ℤ) : Prop :=
  HasSum (ratExpTerm (ratLogSeries c)) (toRatPowerSeries A)

/-- Logarithmic-derivative numerator `c_A(n) = A002129(n) * 2 * A006519(n)` of OEIS A161800. -/
def hannaLogCoeff (n : ℕ) : ℤ :=
  a002129 n * (2 * (a006519 n : ℤ))

/-- Literal defining specification of OEIS A161800. -/
def IsHannaA161800Series (A : PowerSeries ℤ) : Prop :=
  IsIntExpOfLogCoeffs (fun n => (hannaLogCoeff n : ℚ)) A

noncomputable def hannaSeries : PowerSeries ℤ := Classical.epsilon IsHannaA161800Series
noncomputable def a (n : ℕ) : ℤ := hannaSeries.coeff n

/-- Even nonzero quadrasection `Q_0(q) = ∑_{n ≥ 0} a(4n) q^n` (`OEIS A161801`). -/
noncomputable def Q0 : PowerSeries ℤ := PowerSeries.mk fun n => a (4 * n)

/-- Odd nonzero quadrasection `Q_1(q) = ∑_{n ≥ 0} a(4n + 1) q^n` (`OEIS A161802`). -/
noncomputable def Q1 : PowerSeries ℤ := PowerSeries.mk fun n => a (4 * n + 1)

/-- Oblong exponent `m * (m + 1)` as a natural number for `m : ℤ`. -/
def oblongExp (m : ℤ) : ℕ := (m * (m + 1)).toNat

/-- Bi-infinite Jacobi theta series `θ_3(q) = ∑_{m ∈ ℤ} q^(m^2)` in `ℤ⟦q⟧`. -/
def IsTheta3Series (T : PowerSeries ℤ) : Prop :=
  HasSum (fun m : ℤ => (PowerSeries.X ^ (m.natAbs ^ 2) : PowerSeries ℤ)) T

/-- Normalized Jacobi theta series `Θ_2(q) = q^(-1/4) θ_2(q) = ∑_{m ∈ ℤ} q^(m(m + 1))`. -/
def IsTheta2NormSeries (T : PowerSeries ℤ) : Prop :=
  HasSum (fun m : ℤ => (PowerSeries.X ^ oblongExp m : PowerSeries ℤ)) T

noncomputable def theta3Series : PowerSeries ℤ := Classical.epsilon IsTheta3Series
noncomputable def theta2NormSeries : PowerSeries ℤ := Classical.epsilon IsTheta2NormSeries

/-- Ramanujan's triangular series `ψ(q) = ∑_{n ≥ 0} q^(n(n + 1)/2)` and oblong series
`ψ_obl(q) = ∑_{n ≥ 0} q^(n(n + 1))`, plus unilateral squares `S_sq(q) = ∑_{n ≥ 0} q^(n^2)`. -/
def IsPsiSeries (P : PowerSeries ℤ) : Prop :=
  HasSum (fun n : ℕ => (PowerSeries.X ^ (n * (n + 1) / 2) : PowerSeries ℤ)) P

def IsSquaresSeries (S : PowerSeries ℤ) : Prop :=
  HasSum (fun n : ℕ => (PowerSeries.X ^ (n ^ 2) : PowerSeries ℤ)) S

noncomputable def psiSeries : PowerSeries ℤ := Classical.epsilon IsPsiSeries
noncomputable def squaresSeries : PowerSeries ℤ := Classical.epsilon IsSquaresSeries
noncomputable def psiOblSeries : PowerSeries ℤ :=
  PowerSeries.expand 2 (Nat.succ_ne_zero 1) psiSeries

/-- Euler differential operator `θ_q = q d/dq` on `R⟦q⟧`. -/
noncomputable def eulerTheta {R : Type*} [CommSemiring R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.derivative f

/-- Formal logarithmic-derivative sequence `c_f(n) = [q^n] ((q f'(q)) * f(q)⁻¹)` for a unit
series `f ∈ ℤ⟦q⟧` with `f(0) = 1` (`c_{S_sq}` gives `OEIS A162552`, the coefficients of
`(x S_sq'(x)) / S_sq(x)`, equivalently `log S_sq(x) = ∑_{n ≥ 1} A162552(n) x^n / n`). -/
noncomputable def unitLogDerivCoeff (f : PowerSeries ℤ) (n : ℕ) : ℤ :=
  (eulerTheta f * PowerSeries.invOfUnit f 1).coeff n

/-- Signed Euler factor `(1 - X^k)^(-e)` in `ℤ⟦X⟧` (`k ≥ 1`; `e ≥ 0` uses `(1 - X^k)⁻¹^e`;
`e < 0` uses `(1 - X^k)^(-e)`). -/
noncomputable def eulerFactor (k : ℕ) (e : ℤ) : PowerSeries ℤ :=
  match e with
  | Int.ofNat m => (PowerSeries.invOfUnit (1 - PowerSeries.X ^ k) 1) ^ m
  | Int.negSucc m => (1 - PowerSeries.X ^ k) ^ (m + 1)

/-- Exponent `e_A(k)` in `A(q) = ∏_{k ≥ 1} (1 - q^k)^(-e_A(k))`. -/
def hannaEulerExp (k : ℕ) : ℤ :=
  if k.factorization 2 = 0 then 2 else 3 * (1 - (2 : ℤ) ^ (k.factorization 2))

/-- Positive polynomial exponent `p_F(k) = 4 * (3 * 2^(v_2(k)) - 1)` of `F(X)`. -/
def commonFactorFExp (k : ℕ) : ℕ :=
  4 * (3 * 2 ^ (k.factorization 2) - 1)

/-- Defining series of Paul D. Hanna's sister 2-adic sequence `OEIS A161803`:
`exp(∑_{n ≥ 1} A162552(n) * 2 * A006519(n) * x^n / n)`, where `A162552(n)` are the coefficients
of `(x S_sq'(x)) / S_sq(x)`, equivalently `log S_sq(x) = ∑_{n ≥ 1} A162552(n) x^n / n`. -/
def IsHannaA161803Series (A : PowerSeries ℤ) : Prop :=
  IsIntExpOfLogCoeffs
    (fun n => (unitLogDerivCoeff squaresSeries n * (2 * (a006519 n : ℤ)) : ℚ)) A

noncomputable def hannaA161803Series : PowerSeries ℤ := Classical.epsilon IsHannaA161803Series
noncomputable def a161803 (n : ℕ) : ℤ := hannaA161803Series.coeff n
noncomputable def R0_161803 : PowerSeries ℤ := PowerSeries.mk fun n => a161803 (4 * n)
noncomputable def R1_161803 : PowerSeries ℤ := PowerSeries.mk fun n => a161803 (4 * n + 1)
noncomputable def R3_161803 : PowerSeries ℤ := PowerSeries.mk fun n => a161803 (4 * n + 3)

/-- 3-adic analogue `OEIS A161804`: `exp(∑_{n ≥ 1} A002129(n) * 3 * A038500(n) * q^n / n)`. -/
def IsHannaA161804Series (A : PowerSeries ℤ) : Prop :=
  IsIntExpOfLogCoeffs
    (fun n => (a002129 n * (3 * (a038500 n : ℤ)) : ℚ)) A

noncomputable def hannaA161804Series : PowerSeries ℤ := Classical.epsilon IsHannaA161804Series
noncomputable def a161804 (n : ℕ) : ℤ := hannaA161804Series.coeff n
noncomputable def T0_161804 : PowerSeries ℤ := PowerSeries.mk fun n => a161804 (3 * n)
noncomputable def T1_161804 : PowerSeries ℤ := PowerSeries.mk fun n => a161804 (3 * n + 1)
noncomputable def T2_161804 : PowerSeries ℤ := PowerSeries.mk fun n => a161804 (3 * n + 2)

/-- Infinite `q`-Pochhammer series `(X^step; X^step)_∞ = ∏'_{k ≥ 0} (1 - X^(step * (k + 1)))`. -/
noncomputable def qPochhammerInf (step : ℕ) : PowerSeries ℤ :=
  ∏' k : ℕ, (1 - PowerSeries.X ^ (step * (k + 1)) : PowerSeries ℤ)

/-- Target eta-quotient series `OEIS A132977`, `OEIS A132978`, and `OEIS A092848` for `A161804`. -/
noncomputable def a132977Series : PowerSeries ℤ :=
  qPochhammerInf 6 ^ 8 *
    (PowerSeries.invOfUnit
      (qPochhammerInf 1 * qPochhammerInf 3 * qPochhammerInf 4 * qPochhammerInf 12) 1) ^ 2

noncomputable def a132978Series : PowerSeries ℤ :=
  qPochhammerInf 2 ^ 2 * qPochhammerInf 6 ^ 2 * qPochhammerInf 3 * qPochhammerInf 12 *
    (PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 4) 1) ^ 3

noncomputable def a092848Series : PowerSeries ℤ :=
  qPochhammerInf 1 * qPochhammerInf 6 ^ 3 *
    PowerSeries.invOfUnit (qPochhammerInf 2 * qPochhammerInf 3 ^ 3) 1

/-- Parametric 2-adic rational exponential `A_c(q) = exp(∑_{n ≥ 1} A002129(n) c(v_2(n)) q^n / n)`. -/
def IsParam2AdicExp (c : ℕ → ℚ) (E : PowerSeries ℚ) : Prop :=
  HasSum (ratExpTerm (ratLogSeries fun n => (a002129 n : ℚ) * c (n.factorization 2))) E

end OeisA161800
