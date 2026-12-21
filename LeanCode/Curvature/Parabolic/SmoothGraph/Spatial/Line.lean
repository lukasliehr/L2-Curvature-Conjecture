import Curvature.Parabolic.Translation.Smooth

/-!
# Differentiating a translated path with respect to the displacement

Work at order four for the parameter derivative. Lower to order
two before differentiating the known translation action, where
the derivative is already identified. The injective order change
then gives the translation law for the differentiated path.
-/

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology InnerProductSpace Real ComplexConjugate
noncomputable section

namespace Curvature.Parabolic.SmoothGraph.Spatial
open Sobolev (Domain Hs axis weight Complexified)
local notation "X" => Domain 2

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ : Set E} {T : ℝ} {U V : E × X → C(Icc 0 T,H 4)} {p : E × X}

structure Orbit (Λ : Set E) (U : E × X → C(Icc 0 T,H 4)) : Prop where
  smooth : ContDiffOn ℝ ∞ U (Λ ×ˢ ball 0 1)
  action : ∀ p ∈ Λ ×ˢ ball 0 1, ∀ t, U p t = realTranslate 4 p.2 ℝ (U (p.1,0) t)

def dh (i : Fin 2) (U : E × X → C(Icc 0 T,H 4)) (p : E × X) :=
  fderiv ℝ U p (0,axis i)

theorem orbit_of_values (hU : ContDiffOn ℝ ∞ U (Λ ×ˢ ball 0 1))
    (h : ∀ p ∈ Λ ×ˢ ball 0 1, ∀ t y, Hs.realRepresentative (U p t) y =
      Hs.realRepresentative (U (p.1,0) t) (y+p.2)) : Orbit Λ U := by
  refine ⟨hU,fun p hp t => Translation.ext (by norm_num) _ _ fun y => ?_⟩
  change Hs.realRepresentative (U p t) y =
    Hs.realRepresentative (realTranslate 4 p.2 ℝ (U (p.1,0) t)) y
  rw [Translation.value (by norm_num)]
  exact h p hp t y

theorem Orbit.sub (hu : Orbit Λ U) (hv : Orbit Λ V) : Orbit Λ (U-V) := by
  refine ⟨hu.smooth.sub hv.smooth,fun p hp t => ?_⟩
  simp only [Pi.sub_apply,ContinuousMap.sub_apply,hu.action p hp t,hv.action p hp t,map_sub]

theorem Orbit.lower_dh (hu : Orbit Λ U) (ho : IsOpen Λ) (i : Fin 2)
    (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc 0 T) :
    realLower (by norm_num : (2:ℝ) ≤ 4) 2 ℝ (dh i U p t) =
      Translation.derivative 2 4 (by norm_num) i (U p t) := by
  have hd := ((hu.smooth.contDiffAt ((ho.prod isOpen_ball).mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt
  let L : C(Icc 0 T,H 4) →L[ℝ] H 2 :=
    (realLower (by norm_num : (2:ℝ) ≤ 4) 2 ℝ).comp (ContinuousMap.evalCLM ℝ t)
  let c : ℝ → E × X := fun r => p + r • ((0 : E),axis i)
  have hc : ∀ᶠ r in 𝓝 (0:ℝ), c r ∈ Λ ×ˢ ball 0 1 := by
    have hc' : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
    exact hc'.continuousAt.preimage_mem_nhds ((ho.prod isOpen_ball).mem_nhds (by simpa [c] using hp))
  have h₁ : HasDerivAt (fun r => L (U (c r))) (L (dh i U p)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (hd.hasLineDerivAt (0,axis i))
  have h₂ := Translation.line (by norm_num : (1:ℝ) < 2)
    (by norm_num : (2:ℝ)+1 ≤ 4) (U (p.1,0) t) i p.2
  have he : (fun r => L (U (c r))) =ᶠ[𝓝 (0:ℝ)] fun r =>
      realTranslate 2 (p.2+r • axis i) ℝ
        (realLower (by norm_num : (2:ℝ) ≤ 4) 2 ℝ (U (p.1,0) t)) := by
    filter_upwards [hc] with r hr
    change realLower _ 2 ℝ (U (c r) t) = _
    rw [hu.action _ hr,Translation.lower_comm]
    simp [c]
  rw [hu.action p hp t,Translation.derivative,Translation.partial_comm]
  exact h₁.unique (h₂.congr_of_eventuallyEq he)

theorem Orbit.differentiate (hu : Orbit Λ U) (ho : IsOpen Λ) (i : Fin 2) :
    Orbit Λ (dh i U) := by
  refine ⟨(hu.smooth.fderiv_of_isOpen (ho.prod isOpen_ball)
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const,fun p hp t => ?_⟩
  have h₀ : (p.1,(0 : X)) ∈ Λ ×ˢ ball 0 1 := ⟨hp.1,mem_ball_self zero_lt_one⟩
  apply realLower_injective (by norm_num : (2:ℝ) ≤ 4)
  rw [hu.lower_dh ho i hp,Translation.lower_comm,hu.lower_dh ho i h₀,hu.action p hp t,
    Translation.derivative,Translation.partial_comm]

end Curvature.Parabolic.SmoothGraph.Spatial
