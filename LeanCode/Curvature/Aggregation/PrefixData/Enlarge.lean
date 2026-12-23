import Curvature.Aggregation.PrefixData.Individual

/-!
# Larger constants in the individual estimates

For `st:fd147-3:parameters`, where one number `K ≥ H` covers the individual estimates. A signed
prefix with the comparison constant `H` is a signed prefix with every larger constant, with the same
charts, face norms and transport fields. The chord bound on the whole sphere shows that its caps are
caps for `H`. Hence the individual estimates are monotone in both numbers.
-/

open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event Sign minus)
open TransportCap (Cap RayChart)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

private theorem pinch {K K' a r : ℝ} (h₀ : 0 < K) (h : K ≤ K') (ha : 0 ≤ a)
    (H : K⁻¹ * a ≤ r ∧ r ≤ K * a) : K'⁻¹ * a ≤ r ∧ r ≤ K' * a :=
  ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ h₀ h) ha).trans H.1,
    H.2.trans (mul_le_mul_of_nonneg_right h ha)⟩

/-- A transported chart with a larger comparison constant. -/
def enlargeRay {J : Time.Domain} {D : NormalSlab J Space Space} {v : Event → ℝ} {K K' : ℝ}
    (a : RayChart D v K) (h₀ : 0 < K) (h : K ≤ K') : RayChart D v K' :=
  { a with label := fun t ht z w => pinch h₀ h (by positivity) (a.label t ht z w) }

/-- The half-order norm of a section depends on its metric and not on the comparison constant. -/
theorem sectionHalf_enlarge {J : Time.Domain} {D : NormalSlab J Space Space} {v : Event → ℝ}
    {K K' : ℝ} (a : RayChart D v K) (hK : 1 ≤ K) (hK' : 1 ≤ K') (h : K ≤ K') {t : ℝ}
    (ht : t ∈ J.carrier) (s : ℝ) {r : ℕ} (F : Event → Event [×r]→L[ℝ] ℝ) :
    sectionHalf (enlargeRay a (one_pos.trans_le hK) h).toSliceChart hK' ht s F =
      sectionHalf a.toSliceChart hK ht s F :=
  sectionHalf_eq a.toSliceChart hK ht s
    (P := sectionPlane (enlargeRay a (one_pos.trans_le hK) h).toSliceChart hK' ht s) rfl F

section Signed
variable {C : BaseChoices p} {κ : CapConstants} {S η K K' : ℝ} {hK : 1 ≤ K}

/-- The signed prefix with a larger comparison constant. -/
def enlargeSigned (Z : SignedPrefix (C.signedChoices hK κ) S η) (hK' : 1 ≤ K') (h : K ≤ K') :
    SignedPrefix (C.signedChoices hK' κ) S η where
  q := Z.q
  cap := Z.cap
  threshold := Z.threshold
  datum := Z.datum
  lapse := Z.lapse
  initial := Z.initial
  compared := fun q hq w => pinch (one_pos.trans_le hK) h (by positivity) (Z.compared q hq w)
  branch := Z.branch
  charts := ⟨fun θ => enlargeRay (Z.charts.chart θ) (one_pos.trans_le hK) h,Z.charts.basis,
    Z.charts.smooth,Z.charts.smooth_inverse⟩
  near := Z.near
  size := Z.size
  system := Z.system

variable {Z : SignedPrefix (C.signedChoices hK κ) S η} {hK' : 1 ≤ K'} {h : K ≤ K'}

/-- The face data are the same, with any larger constant `K_f`. -/
theorem enlargeSigned_face {Kf Kf' R : ℝ} (H : Z.FaceInput Kf R) (hf : Kf ≤ Kf') :
    (enlargeSigned Z hK' h).FaceInput Kf' R := by
  have e (F : CutField) (v : ℝ) (θ : Sphere) :
      (enlargeSigned Z hK' h).firstNorm F v θ = Z.firstNorm F v θ := by
    have e₁ : (enlargeSigned Z hK' h).capHalf v θ (F.tensor Z.phase θ) =
        Z.capHalf v θ (F.tensor Z.phase θ) :=
      sectionHalf_enlarge (Z.charts.chart θ) hK hK' h _ v _
    rw [SignedPrefix.firstNorm,SignedPrefix.firstNorm]
    exact congrArg₂ (· + ·) rfl e₁
  exact SignedPrefix.FaceInput.mono (X := enlargeSigned Z hK' h)
    { H with first := fun F v θ => (e F v θ).trans_le (H.first F v θ) } hf le_rfl

/-- A cap for the larger constant is a cap for the original one if the chord bound holds there. -/
def returnCap (b : Cap (enlargeSigned Z hK' h).transport)
    (hc : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ν : Sphere, Z.transport.slab.length q
      (Z.transport.N q θ - Z.transport.N q ν) ≤ K * ‖(θ : Space) - ν‖) : Cap Z.transport where
  toDatum := b.toDatum
  j := b.j
  dyadic := b.dyadic
  chord := fun q hq θ _ => hc q hq θ b.ν

variable (b : Cap (enlargeSigned Z hK' h).transport)
    (hc : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ν : Sphere, Z.transport.slab.length q
      (Z.transport.N q θ - Z.transport.N q ν) ≤ K * ‖(θ : Space) - ν‖) {ε : ℝ} (hε : 0 ≤ ε)
include hε

theorem firstOrder_enlarge (H : (returnCap b hc).FirstOrder ε) : b.FirstOrder ε := by
  have h₁ : K * ε ≤ K' * ε := mul_le_mul_of_nonneg_right h hε
  have h₂ := ENNReal.ofReal_le_ofReal h₁
  exact ⟨H.near,H.own_chi.trans h₂,H.own_d.trans h₂,fun q hq θ hθ => (H.trace q hq θ hθ).trans h₁,
    H.centre.trans h₂,fun q hq θ => (H.slope q hq θ).trans h₁,H.increment.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ b.δ_pos.le))⟩

theorem split_enlarge {Ksh Ks : ℝ} (hs : Ksh ≤ Ks) {X Y : Event → Sphere → Tensor Space 0 2}
    (H : (returnCap b hc).Split ε Ksh X Y) : b.Split ε Ks X Y := by
  have h₁ : Ksh * ε ≤ Ks * ε := mul_le_mul_of_nonneg_right hs hε
  have h₂ := ENNReal.ofReal_le_ofReal h₁
  exact ⟨H.borel_X,H.borel_Y,H.sum,fun q hq θ hθ => (H.small q hq θ hθ).trans h₁,
    H.own_chi.trans h₂,H.centre.trans h₂,fun θ hθ q hq => (H.increment θ hθ q hq).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ b.δ_pos.le))⟩

end Signed

private theorem chord_transfer {S K : ℝ} {T T' : TransportedDatum S} {σ σ' : Sign} (e : T' = T)
    (e' : σ' = σ) (h : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ν : Sphere, T.slab.length q
      (PhaseSlab.normal (increasing T σ) q θ - PhaseSlab.normal (increasing T σ) q ν) ≤
        K * ‖(θ : Space) - ν‖) : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ν : Sphere, T'.slab.length q
      (PhaseSlab.normal (increasing T' σ') q θ - PhaseSlab.normal (increasing T' σ') q ν) ≤
        K * ‖(θ : Space) - ν‖ := by
  subst e e'
  exact h

/-- The unit normal of both increasing branches is the normal of `u = u_-`. -/
theorem Base.increasing_normal {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C μ ε) (σ : Sign) {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    PhaseSlab.normal (increasing X.T σ) q θ = PhaseSlab.normal X.phase q θ := by
  refine congrArg Prod.snd (agree_fields (P := increasing X.T σ) (Q := X.phase) (ν := θ)
    (fun q hq => (X.increasing_eq σ hq θ).trans ?_) hq).2.2.1
  change _ = -(-1 * X.T.u minus (q.1,q.2,θ))
  rw [neg_one_mul,neg_neg]

/-- The individual estimates hold with all larger numbers `H` and `K_sh`. -/
theorem IndividualEstimates.mono {C : IndividualChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} {D : Domain C.toDomainChoices X} {κ : IndividualCaps C}
    {H H' Ksh Ks : ℝ} {hH : 1 ≤ H} (E : IndividualEstimates X D κ hH Ksh) (h : H ≤ H')
    (hs : Ksh ≤ Ks) : IndividualEstimates X D κ (hH.trans h) Ks := by
  have hη : 0 ≤ X.record.q.η := X.record.capSize_le.1.trans (X.initial.1.2.1.trans
    (X.initial.1.2.2.1.trans (X.initial.1.2.2.2.1.trans X.initial.1.2.2.2.2.1)))
  have h₁ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hη)
  refine ⟨fun σ => ?_,fun x => (E.cutoff x).trans hs,fun q hq θ ν =>
    pinch (one_pos.trans_le hH) h (norm_nonneg _) (E.chord q hq θ ν),fun r θ v t ht =>
      (E.weights r θ v t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h ?_)),
    fun θ v t ht => (E.normals θ v t ht).trans h₁,E.coefficients.trans h₁⟩
  · obtain ⟨Z,hZ,hF,h₂,h₃⟩ := E.signed σ
    have hc := chord_transfer (K := H) hZ.datum hZ.branch fun q hq θ ν => by
      rw [X.increasing_normal σ hq,X.increasing_normal σ hq]
      exact (E.chord q hq θ ν).2
    exact ⟨enlargeSigned Z (hH.trans h) h,⟨hZ.sign,hZ.cap,hZ.datum,hZ.branch,hZ.basis,hZ.graph,
      hZ.system⟩,enlargeSigned_face hF h,fun b hb => firstOrder_enlarge b hc hη
        (h₂ (returnCap b hc) hb),fun U W hU b hb => split_enlarge b hc hη hs
          (h₃ U W hU (returnCap b hc) hb)⟩
  · rw [Base.e]
    positivity

end Curvature.Aggregation.PrefixData
