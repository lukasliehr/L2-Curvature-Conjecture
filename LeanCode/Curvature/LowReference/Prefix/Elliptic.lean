import Curvature.LowReference.Prefix.EllipticData

/-!
# Uniform elliptic inputs on the prepared slices

Lemma `st:fd180-2:elliptic`. The low choices give thresholds for the distortion and the size, and
elliptic parameters with `Λ = 2` and `R_* = R_b`, such that every normal record below them carries
the data of `st:fm154-4:normal-data`, `st:fm154-4:potential-data` and `st:fd171-2:data` on its own
product, frame and potential. An admissible family and its tolerances can be prescribed. The case
of the numerical family is a consequence. The comparison with the initial metric gives the chart
bounds on every leaf and the vacuum budget bounds the Ricci tensor and the rotations of the frame.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.NormalRecord

open Harmonic (X)
open Initial.Annulus (Parameters)
open LeafHessian (HessianData Tolerances initialTolerance initialTolerance_pos numerical_tolerances
  timeTolerance timeTolerance_pos)
open Optical.Lapse

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Lemma** `st:fd180-2:elliptic` with a prescribed admissible family `V` and prescribed
tolerances `γ, β`. The thresholds and the parameters are chosen after the low choices, the family
and the tolerances, before the multipliers `C₀, M, d_*`, the size and the record. The bounds give
the data on the fields of the record: `Record.EllipticBounds.potentialData` at the parameters `P`,
`Record.EllipticBounds.forcingData` at `(2,2L)` and `Record.jetData` with its potential
`Record.jetData_potential`. -/
theorem elliptic_prescribed (L : Low p) {V : ℝ → ℝ} {γ β : ℝ} (hT : Tolerances V γ β) :
    ∃ (d₁ δ₁ : ℝ) (P : PotentialParameters), 0 < d₁ ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧ P.Λ = 2 ∧
      P.R = L.radius ∧ P.N = V ∧ P.γ = γ ∧ P.β = β ∧ 2^15 ≤ P.K ∧
      ∀ {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε), μ.d ≤ d₁ → N.q.m ≤ δ₁ →
        N.EllipticBounds P := by
  obtain ⟨b,hb,budget⟩ := vacuum_budget
  have hC := L.exterior.one_le_C
  have hR := L.radius_le.1
  let P : PotentialParameters := {
    Λ := 2
    L := 4 * L.exterior.C
    R := L.radius
    K := max (2^15) (4*b)
    N := V
    γ := γ
    β := β
    one_le_Λ := one_le_two
    one_le_L := by linarith
    one_le_R := by linarith
    one_le_K := le_max_of_le_left (by norm_num)
    tolerances := hT }
  refine ⟨timeTolerance γ,min 1 (initialTolerance L.K₀ γ),P,timeTolerance_pos hT.first,
    lt_min one_pos (initialTolerance_pos L.one_le_K₀ hT.first.1),min_le_left _ _,rfl,rfl,rfl,rfl,
    rfl,le_max_left _ _,fun {μ ε} N hd hm => ⟨rfl,fun {t} ht => ?_,le_rfl⟩⟩
  have hm₁ : N.q.m ≤ 1 := hm.trans (min_le_left _ _)
  have hi : N.datum.framed.initialError ≤ ENNReal.ofReal (L.K₀ * N.q.m) :=
    N.initial.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left N.sizes.2.2.2.1 (zero_le_one.trans L.one_le_K₀)))
  have hD : N.datum.framed.distortion ≤ ENNReal.ofReal (timeTolerance γ) :=
    N.datum.shear.trans (ENNReal.ofReal_le_ofReal hd)
  obtain ⟨h₁,h₂⟩ := N.datum.framed.leaf_comparison L.one_le_K₀ hT.first
    (hm.trans (min_le_right _ _)) hi hD ht
  have h := N.normalData.hessian_data (R₀ := L.radius) (by linarith) hb hT.first hT.second hm₁ ht
    h₁ h₂ (Framed.budget_parts (budget N.normalData hm₁ (fun r hr => N.comparable hr) ht))
  exact {
    radius := h.radius
    bound := h.bound.trans (le_max_right _ _)
    tolerance := h.tolerance
    second := h.second
    comparable := h.comparable
    errors := h.errors
    bounds := h.bounds.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)) }

/-- **Lemma** `st:fd180-2:elliptic`. The thresholds and the elliptic parameters, with numerical
tolerances `γ, β ∈ (0,1/10)`, depend on the low choices only. -/
theorem elliptic (L : Low p) : ∃ (d₁ δ₁ : ℝ) (P : PotentialParameters), 0 < d₁ ∧ 0 < δ₁ ∧
    δ₁ ≤ 1 ∧ P.Λ = 2 ∧ P.R = L.radius ∧ P.γ ∈ Ioo (0:ℝ) (1/10) ∧ P.β ∈ Ioo (0:ℝ) (1/10) ∧
      ∀ {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε), μ.d ≤ d₁ → N.q.m ≤ δ₁ →
        N.EllipticBounds P := by
  obtain ⟨γ,β,hT⟩ := numerical_tolerances
  obtain ⟨d₁,δ₁,P,h₁,h₂,h₃,h₄,h₅,-,h₆,h₇,-,h⟩ := elliptic_prescribed.{u} L hT
  exact ⟨d₁,δ₁,P,h₁,h₂,h₃,h₄,h₅,h₆ ▸ hT.first,h₇ ▸ hT.second,h⟩

end Curvature.NormalRecord
