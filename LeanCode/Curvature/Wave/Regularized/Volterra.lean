import Curvature.Optical.Volterra

/-!
# Smooth linear evolution on a fixed Banach space

For `st:a3-linear-wave:euclidean`, use the Volterra equivalence on
continuous paths. Uniqueness concerns agreement throughout the closed
interval and imposes no conditions on the extensions off it.
-/

open Filter Set Curvature.CurveIntegral Curvature.Optical
open scoped ContDiff

namespace Curvature.Wave.Regularized

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {A : ℝ → E →L[ℝ] E} {f : ℝ → E}

theorem evolution (hT : 0 < T) (hA : ContDiffOn ℝ ∞ A (Icc 0 T))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T)) (u₀ : E) :
    ∃ u : ℝ → E, u 0 = u₀ ∧ ContDiffOn ℝ ∞ u (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt u (A t (u t) + f t) (Icc 0 T) t) ∧
      ∀ w : ℝ → E, w 0 = u₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt w (A t (w t) + f t) (Icc 0 T) t) →
        EqOn w u (Icc 0 T) := by
  let B : Path 0 T (E →L[ℝ] E) := ⟨A ∘ Subtype.val, hA.continuousOn.restrict⟩
  let g : Path 0 T E := ⟨f ∘ Subtype.val, hf.continuousOn.restrict⟩
  let q : Icc 0 T := ⟨0,left_mem_Icc.mpr hT.le⟩
  obtain ⟨v,⟨h₀,hd,_⟩,hu⟩ := volterra_solution hT q B g u₀
  have heA : EqOn (extend hT.le B) A (Icc 0 T) :=
    fun t ht => extend_coe hT.le B ⟨t,ht⟩
  have hef : EqOn (extend hT.le g) f (Icc 0 T) :=
    fun t ht => extend_coe hT.le g ⟨t,ht⟩
  refine ⟨extend hT.le v, (extend_coe hT.le v q).trans h₀,
    (volterra_regular hT hd).2 (hA.congr heA) (hf.congr hef), ?_, ?_⟩
  · intro t ht
    have he : extend hT.le v t = v ⟨t,ht⟩ := extend_coe hT.le v ⟨t,ht⟩
    rw [he]
    exact hd ⟨t,ht⟩
  · intro w hw hw'
    have hc : ContinuousOn w (Icc 0 T) := fun t ht => (hw' t ht).continuousWithinAt
    let W : Path 0 T E := ⟨w ∘ Subtype.val,hc.restrict⟩
    have heW : EqOn (extend hT.le W) w (Icc 0 T) :=
      fun t ht => extend_coe hT.le W ⟨t,ht⟩
    have hW (t : Icc 0 T) :
        HasDerivWithinAt (extend hT.le W) (B t (W t) + g t) (Icc 0 T) t :=
      (hw' _ t.property).congr_of_mem heW t.property
    have hEq := hu W ⟨hw,hW,(volterra_regular hT hW).1⟩
    rw [← hEq]
    exact heW.symm

end Curvature.Wave.Regularized
