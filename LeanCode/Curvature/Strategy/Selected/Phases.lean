import Curvature.Strategy.Selected.Data
import Curvature.Strategy.Selected.Restriction

/-!
# The framed product of a selected datum with its signed phases

For `st:fd152-4:selected`. The original signed phases become a pair of phases of the framed
normal product in the original labels. With the vacuum equation, maximality, the Coulomb condition,
`0 < n ≤ 1`, the limit of the lapse on every leaf and the distortion this is the geometry of the
provisional prefixes, with the cap fields and the cap phases of the signed input.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy

open Angular (Space Sphere)
open Harmonic (X)
open Optical.Lapse (slab)
open Optical.NormalData (plus minus)
open Provisional (Choices PhasePair Geometry)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

theorem length_zero {s : ℝ} (B : Optical.Lapse.Framed s) (z : Optical.NormalData.Event) :
    B.product.length z 0 = 0 := by
  change √(B.g z 0 0) = 0
  rw [map_zero,Real.sqrt_zero]

/-- The original signed phases in the labels Ψ of the base leaf. -/
def Phases.inLabels {S : Slab.{u}} (Q : Phases S) (Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) :
    PhasePair (S.framed Ψ) where
  u σ q := Q.u σ (S.coords Ψ (q.1,q.2.1),q.2.2)
  smooth σ := Optical.Lapse.Labels.param_smooth (S.coords_product Ψ) (Q.smooth σ)
  equation σ p hp θ := by
    have hφ : SmoothScalar A₄ fun q => Q.u σ (q,θ) := (Q.signed σ θ).smooth_u
    have hz : p ∈ slab S.τ := ⟨hp,mem_univ _⟩
    exact (Optical.Lapse.Labels.rate_push (S.coords_product Ψ) S.setting hφ hz).trans
      ((Q.equation σ θ _).trans (congrArg (-σ.val * ·)
        (Optical.Lapse.Labels.slope_push (S.coords_product Ψ) S.setting hφ hz).symm))
  regular σ p hp θ h := by
    have hφ : SmoothScalar A₄ fun q => Q.u σ (q,θ) := (Q.signed σ θ).smooth_u
    have hz : p ∈ slab S.τ := ⟨hp,mem_univ _⟩
    have hg : (S.framed Ψ).product.grad p (fun q => Q.u σ (S.coords Ψ (q.1,q.2),θ)) = 0 := by
      change ((S.framed Ψ).product.h p.1 p.2).inverse
        (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) (fun x => Q.u σ (S.coords Ψ (p.1,x),θ)) p.2) = 0
      exact (congrArg _ (mfderiv_eq_fderiv.trans h)).trans (map_zero _)
    have hs := Optical.Lapse.Labels.slope_push (S.coords_product Ψ) S.setting hφ hz
    have hl : (S.framed Ψ).product.length p
        ((S.framed Ψ).product.grad p fun q => Q.u σ (S.coords Ψ (q.1,q.2),θ)) = 0 :=
      (congrArg ((S.framed Ψ).product.length p) hg).trans (length_zero _ p)
    exact (Q.positive σ θ (S.coords Ψ p)).ne' (hs.symm.trans hl)

namespace Selected.Datum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A} {P : Choices p} {q : Numbers} (Y : Datum.{u} P q)

/-- The lapse tends to one at infinity on every leaf, in the labels. -/
theorem lapse_limit : ∀ t ∈ Icc 0 Y.S,
    Tendsto (fun x => Y.framed.n (t,x)) (cocompact Space) (𝓝 1) := by
  intro t ht
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  obtain ⟨K,hK,h⟩ := Y.development.asymptotic ⟨t,ht⟩ e he
  let l := (Y.R.S.labels Y.R.label ⟨t,ht⟩).toHomeomorph
  have hc : IsCompact (l ⁻¹' K) := l.isCompact_preimage.mpr hK
  filter_upwards [hc.compl_mem_cocompact] with x hx
  exact h (l x) hx

/-- The framed product of a selected datum with its original signed phases. -/
def geometry : Geometry Y.S q.d where
  toFramed := Y.framed
  time := Y.length.2
  lapse z _ := Y.R.lapse_le (Y.R.S.coords Y.R.label z)
  limit := Y.lapse_limit
  vacuum := Y.R.S.framed_vacuum Y.R.label
  maximal := Y.R.S.framed_maximal Y.R.label
  coulomb := Y.R.S.framed_coulomb Y.R.label Y.R.small.coulomb
  nonneg := q.nonneg
  shear := Y.shear
  phases := Y.R.phases.inLabels Y.R.label

/-- The cap fields and the cap phases of a selected datum. -/
theorem initial : Y.geometry.Initial P.toPreparation Y.input Y.threshold where
  metric x := (Y.cap_fields x).1
  second x u v := (Y.framed.product_k (0,x) u v).symm.trans ((Y.cap_fields x).2 u v)
  incoming x θ := (Y.cap_phases x θ).1
  outgoing x θ := (Y.cap_phases x θ).2

end Selected.Datum
end Curvature.Strategy
