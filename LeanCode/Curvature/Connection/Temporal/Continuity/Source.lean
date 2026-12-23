import Curvature.Connection.Temporal.Continuity.Coefficients

/-!
# The source of the scalar equations

For `st:connection:temporal-norms:continuity`, step 1. The signed lists of `st:connection:A0`(c)
express the leaf Laplacian of `A₀` in products `P Q₁` and `P P U`. The factors and their time
derivatives are uniformly bounded paths, with P at every exponent `r ≥ 2`, `Q₁` in `L²` and U in
`L⁶`. Hence the source and its time derivative are controlled in `L^{42/41}`, `L^{6/5}` and
`L^{3/2}`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Bel (ChartSmooth)
open Optical.NormalData (Event)
open FrameAlgebra (temporalFamily)

/-- Reciprocal exponents are compared as real numbers. -/
theorem exponent_sum {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : p.toReal⁻¹ + q.toReal⁻¹ = r.toReal⁻¹) : p⁻¹ + q⁻¹ = r⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr
    ⟨ENNReal.inv_ne_top.mpr hp,ENNReal.inv_ne_top.mpr hq⟩) (ENNReal.inv_ne_top.mpr hr),
    ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp) (ENNReal.inv_ne_top.mpr hq),
    ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_inv,h]

theorem exponent_le {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤) (h : p.toReal ≤ q.toReal) : p ≤ q :=
  (ENNReal.toReal_le_toReal hp hq).mp h

namespace Bounded

variable {D : Type*} {m : D → Model} {L : Fin 4 → Fin 4 → SignedList temporalFamily} {Λ : ℝ}
  {K : ℝ≥0} {p q r : ℝ≥0∞} (C : Bounded m L Λ K)
include C

local notation "𝐒" => fun d => Model.toSlab (m d)

theorem along {F : D → Event → ℝ} (hp : 1 ≤ p) (i : Fin 3)
    (h : ∀ α, Rated 𝐒 p fun d => (m d).dx α (F d)) : Rated 𝐒 p fun d => (m d).along i (F d) :=
  .sum _ hp fun α _ => .top_mul hp (C.frame i α) (h α)

/-- A derivative of a mixed entry is a signed derivative of the lowered entry. -/
theorem mixed_der (hp : 1 ≤ p) (v : Event) {μ α β : Fin 4}
    (h : Rated 𝐒 p fun d => (m d).der v ((m d).A μ α β)) :
    Rated 𝐒 p fun d => (m d).der v ((m d).U μ α β) :=
  Rated.congr (.const_mul hp (sign α) h) fun d _ hz =>
    (Slab.der_const_mul _ ((C.valid d).smooth_A μ α β) hz).symm

theorem pot (h₂ : 2 ≤ r) (b : FrameAlgebra.pot.Index) : Rated 𝐒 r fun d => (m d).pot b := by
  cases b with
  | inl b => exact .const_mul (one_le_two.trans h₂) _ (C.space h₂ b.1 b.2.1 b.2.2)
  | inr i => exact C.accel h₂ i

theorem der₁ (b : FrameAlgebra.der.Index) : Rated 𝐒 2 fun d => (m d).der₁ b := by
  rcases b with (b | b) | b
  · exact C.along one_le_two b.1 fun α =>
      C.mixed_der one_le_two _ (C.space_part b.2.1 b.2.2.1 b.2.2.2 α)
  · exact .top_mul one_le_two C.inverse
      (C.mixed_der one_le_two _ (C.space_rate b.1 b.2.1 b.2.2))
  · exact C.along one_le_two b.1 fun α =>
      C.mixed_der one_le_two _ (C.time_part le_rfl b.2.1 b.2.2 α)

theorem connection (b : Family.conn.Index) : Rated 𝐒 6 fun d => (m d).connection b := by
  cases b with
  | inl b => exact .const_mul (by norm_num) _ (C.space (by norm_num) b.1 b.2.1 b.2.2)
  | inr b => exact .const_mul (by norm_num) _ (C.time b.1 b.2)

/-- A signed list is controlled at p if `1/r + 1/2 = 1/p` and `2/s + 1/6 = 1/p`. -/
theorem signed {s : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (h₁ : r⁻¹ + 2⁻¹ = p⁻¹) (h₂ : s⁻¹ + s⁻¹ = q⁻¹) (h₃ : q⁻¹ + 6⁻¹ = p⁻¹)
    (l : SignedList temporalFamily) : Rated 𝐒 p fun d => (m d).signed l := by
  have hg (b : temporalFamily.Index) : Rated 𝐒 p fun d => (m d).generator b := by
    cases b with
    | inl b => exact .mul h₁ hp (C.pot hr b.1) (C.der₁ b.2)
    | inr b => exact .mul h₃ hp (.mul h₂ hq (C.pot hs b.1.1) (C.pot hs b.1.2)) (C.connection b.2)
  induction l with
  | nil => exact ⟨fun _ => .const 0,Unif.zero,Unif.zero.congr fun d z _ =>
      (congrFun (Slab.der_const (S := (m d).toSlab) (v := ((1:ℝ),0)) 0) z).symm⟩
  | cons x l ih => exact .add hp (.const_mul hp _ (hg x.2)) ih

/-- The three rows of exponents in the proof. -/
theorem signed_first (l : SignedList temporalFamily) : Rated 𝐒 (42/41) fun d => (m d).signed l :=
  C.signed (q := 21/17) (r := 21/10) (s := 42/17)
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_sum (by simp) (by simp) (by simp) (by norm_num))
    (exponent_sum (by simp) (by simp) (by simp) (by norm_num))
    (exponent_sum (by simp) (by simp) (by simp) (by norm_num)) l

theorem signed_second (l : SignedList temporalFamily) : Rated 𝐒 (6/5) fun d => (m d).signed l :=
  C.signed (q := 3/2) (r := 3) (s := 3)
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_sum (by simp) (by simp) (by simp) (by norm_num))
    (exponent_sum (by simp) (by simp) (by simp) (by norm_num))
    (exponent_sum (by simp) (by simp) (by simp) (by norm_num)) l

theorem signed_third (l : SignedList temporalFamily) : Rated 𝐒 (3/2) fun d => (m d).signed l :=
  C.signed (q := 2) (r := 6) (s := 4)
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_le (by simp) (by finiteness) (by norm_num))
    (exponent_sum (by simp) (by simp) (by simp) (by norm_num))
    (exponent_sum (by simp) (by simp) (by simp) (by norm_num))
    (exponent_sum (by simp) (by simp) (by simp) (by norm_num)) l

end Bounded

end Curvature.Connection.Temporal.Continuity
