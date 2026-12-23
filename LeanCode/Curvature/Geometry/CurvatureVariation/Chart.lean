import Curvature.Geometry.CurvatureVariation.Family
import Curvature.Geometry.MetricDefinitions.Core

/-!
# Differentiating the Christoffel formula in one chart

For `st:geometry:curvature-variation`, let `G` be a jointly smooth family
of chart metrics of any signature. The coefficients of the connections
are jointly smooth. Lowering the output slot and differentiating the
Koszul formula in time leaves the corrected spatial derivatives of `∂ₜG`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Geometry.CurvatureVariation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {U : Set E} {G : ℝ × E → Form E} {z : ℝ × E}

/-- The Christoffel symbols at each time, computed in the space variable. -/
def symbols (G : ℝ × E → Form E) (z : ℝ × E) : E →L[ℝ] E →L[ℝ] E :=
  christoffel (fun y => G (z.1,y)) z.2

/-- The covariant derivative of a form with differential `d` and value `h`. -/
def corrected (Γ : E →L[ℝ] E →L[ℝ] E) (d : E →L[ℝ] Form E) (h : Form E) (u v w : E) : ℝ :=
  d u v w - h (Γ u v) w - h v (Γ u w)

/-- A jointly smooth family of metrics on an open chart domain. -/
structure Metrics (J : Set ℝ) (U : Set E) (G : ℝ × E → Form E) : Prop where
  smooth : ContDiffOn ℝ ∞ G (J ×ˢ U)
  metric : ∀ t ∈ J, IsMetricOn (fun y => G (t,y)) U

namespace Metrics

variable (h : Metrics J U G) (hJ : Interval J)
include h

theorem isOpen (hz : z ∈ J ×ˢ U) : IsOpen U := (h.metric z.1 hz.1).isOpen

theorem symm (hz : z ∈ J ×ˢ U) (u v : E) : G z u v = G z v u :=
  (h.metric z.1 hz.1).symm z.2 hz.2 u v

theorem invertible (hz : z ∈ J ×ˢ U) : (G z).IsInvertible :=
  (h.metric z.1 hz.1).invertible z.2 hz.2

theorem symbols_symm (hz : z ∈ J ×ˢ U) (u v : E) : symbols G z u v = symbols G z v u :=
  (h.metric z.1 hz.1).christoffel_symm hz.2 u v

theorem lowered (hz : z ∈ J ×ˢ U) (u v w : E) : G z (symbols G z u v) w =
    (1/2 : ℝ) * (space G z u v w + space G z v u w - space G z w u v) :=
  (h.metric z.1 hz.1).christoffel_lower hz.2 u v w

include hJ

/-- The coefficients of the connection are jointly smooth. -/
theorem symbols_smooth [CompleteSpace E] : ContDiffOn ℝ ∞ (symbols G) (J ×ˢ U) := by
  intro z hz
  have hU := h.isOpen hz
  refine ContDiffOn.contDiffWithinAt ?_ hz
  have hi : ContDiffOn ℝ ∞ (fun z => (G z).inverse) (J ×ˢ U) := fun z hz =>
    ((h.invertible hz).contDiffAt_map_inverse (n := ∞)).comp_contDiffWithinAt z (h.smooth z hz)
  have hd := space_smooth hJ hU h.smooth
  let L' : Lin (Lin E (Lin E (Lin E ℝ))) (Lin E (Lin E (Lin E ℝ))) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (Lin E ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hf := L'.contDiff.comp_contDiffOn hd
  let L : Lin (Lin E (Lin E ℝ)) (Lin E (Lin E ℝ)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiffOn ℝ ∞ (fun _ : ℝ × E => L) (J ×ˢ U) := contDiffOn_const
  have hk : ContDiffOn ℝ ∞ (fun z => koszul (space G z)) (J ×ˢ U) :=
    ((hd.add hf).sub (hL.clm_comp hf)).const_smul (1 / 2 : ℝ)
  exact ((ContinuousLinearMap.compL ℝ E (Lin E ℝ) E).contDiff.comp_contDiffOn hi).clm_comp hk

theorem rate_symm (hz : z ∈ J ×ˢ U) (u v : E) : rate J G z u v = rate J G z v u := by
  have hd := hasRate' hJ h.smooth hz
  have hh (u v : E) := (hd.clm_apply (hasDerivWithinAt_const z.1 J u)).clm_apply
    (hasDerivWithinAt_const z.1 J v)
  have he := (hJ.unique z.1 hz.1).eq_deriv _ (hh u v) ((hh v u).congr
    (fun s hs => h.symm (z := (s,z.2)) ⟨hs,hz.2⟩ u v) (h.symm hz u v))
  simpa using he

/-- The time derivative of the coefficients, with the output slot lowered. -/
theorem variation [CompleteSpace E] (hz : z ∈ J ×ˢ U) (u v w : E) :
    let C := corrected (symbols G z) (space (rate J G) z) (rate J G z)
    G z (rate J (symbols G) z u v) w = (1/2 : ℝ) * (C u v w + C v u w - C w u v) := by
  have hU := h.isOpen hz
  have hG := hasRate' hJ h.smooth hz
  have hΓ := hasRate' hJ (h.symbols_smooth hJ) hz
  have hS := hasRate' hJ (space_smooth hJ hU h.smooth) hz
  rw [rate_space hJ hU h.smooth hz] at hS
  have c (a : E) := hasDerivWithinAt_const z.1 J a
  have h₁ := (hG.clm_apply ((hΓ.clm_apply (c u)).clm_apply (c v))).clm_apply (c w)
  have hs (a b d : E) := ((hS.clm_apply (c a)).clm_apply (c b)).clm_apply (c d)
  have h₂ := (((hs u v w).add (hs v u w)).sub (hs w u v)).const_mul (1/2 : ℝ)
  have he := (hJ.unique z.1 hz.1).eq_deriv _ h₁ (h₂.congr
    (fun s hs => h.lowered (z := (s,z.2)) ⟨hs,hz.2⟩ u v w) (h.lowered hz u v w))
  simp only [map_zero, add_zero, add_apply] at he
  have e₁ := h.symbols_symm hz v u
  have e₂ := h.symbols_symm hz w u
  have e₃ := h.symbols_symm hz w v
  have s₁ := h.rate_symm hJ hz v (symbols G z u w)
  have s₂ := h.rate_symm hJ hz u (symbols G z v w)
  simp only [corrected,e₁,e₂,e₃]
  linarith only [he,s₁,s₂]

theorem space_rate_symm (hz : z ∈ J ×ˢ U) (u v w : E) :
    space (rate J G) z u v w = space (rate J G) z u w v := by
  have hs := hasSpace (h.isOpen hz) (rate_smooth hJ (h.isOpen hz) h.smooth) hz
  have h₁ (v w : E) := hasFDerivAt_eval (hasFDerivAt_eval hs v) w
  have he : (fun y => rate J G (z.1,y) v w) =ᶠ[𝓝 z.2] fun y => rate J G (z.1,y) w v := by
    filter_upwards [(h.isOpen hz).mem_nhds hz.2] with y hy using
      h.rate_symm hJ (z := (z.1,y)) ⟨hz.1,hy⟩ v w
  have := he.fderiv_eq (𝕜 := ℝ)
  rw [(h₁ v w).fderiv,(h₁ w v).fderiv] at this
  rw [space,hs.fderiv]
  exact congrArg (fun A : E →L[ℝ] ℝ => A u) this

/-- The same formula with the output slot in the first slot of the form. -/
theorem variation' [CompleteSpace E] (hz : z ∈ J ×ˢ U) (u v w : E) :
    let C := corrected (symbols G z) (space (rate J G) z) (rate J G z)
    G z (rate J (symbols G) z u v) w = (1/2 : ℝ) * (C u w v + C v w u - C w u v) := by
  have he (a b c : E) : corrected (symbols G z) (space (rate J G) z) (rate J G z) a b c =
      corrected (symbols G z) (space (rate J G) z) (rate J G z) a c b := by
    simp only [corrected,h.space_rate_symm hJ hz a b c,
      h.rate_symm hJ hz (symbols G z a b) c,h.rate_symm hJ hz b (symbols G z a c)]
    ring
  rw [h.variation hJ hz,he u v w,he v u w]

end Metrics
end Curvature.Geometry.CurvatureVariation
