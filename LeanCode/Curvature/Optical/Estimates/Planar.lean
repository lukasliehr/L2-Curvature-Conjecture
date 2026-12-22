import Curvature.Optical.Estimates.Cutoff
import Curvature.Initial.Planar.Lines

/-!
# Planar endpoint estimate

Part 11, `st:fm109-2:planar-one`. Each coordinate line uses the unit
vector in the Euclidean plane. Multiplication and Tonelli give the
product of the two directional integrals with constant one.
-/

open MeasureTheory
open scoped ENNReal

namespace Curvature.Optical
open Sobolev (axis Domain)
open Sobolev.Grid (plane volume_plane)
open Initial.Planar (axes)

variable {g : Domain 2 → ℝ}

private theorem planar_line (hg : ContDiff ℝ 1 g) {l : ℝ → Domain 2}
    (hl : ContDiff ℝ 1 l) (hk : HasCompactSupport (g ∘ l))
    {i : Fin 2} (he : ∀ t, HasDerivAt l (axis i) t) (x : ℝ) :
    ‖g (l x)‖ₑ ≤ ∫⁻ t, ‖fderiv ℝ g (l t) (axis i)‖ₑ := by
  apply (HasCompactSupport.enorm_le_lintegral_Ici_deriv (hg.comp hl) hk x).trans
  apply (setLIntegral_le_lintegral _ _).trans_eq
  exact lintegral_congr fun t => congrArg (‖·‖ₑ)
    (((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (he t)).deriv)

/-- The squared estimate before bounding either partial by the full gradient. -/
theorem planar_product (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) :
    eLpNorm g 2 volume ^ 2 ≤
      eLpNorm (fun z => fderiv ℝ g z (axis 0)) 1 volume *
      eLpNorm (fun z => fderiv ℝ g z (axis 1)) 1 volume := by
  let D := fun (i : Fin 2) (z : ℝ × ℝ) => ‖fderiv ℝ g (plane z) (axis i)‖ₑ
  have hm (i : Fin 2) : Measurable fun z => ‖fderiv ℝ g z (axis i)‖ₑ :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable.enorm
  have hD (i) : Measurable (D i) := (hm i).comp plane.continuous.measurable
  have hs : IsCompact (tsupport (g ∘ plane)) := hk.comp_homeomorph plane.toHomeomorph
  have hsq : eLpNorm g 2 volume ^ 2 = ∫⁻ z, ‖g z‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := volume) (p := 2) two_ne_zero
  rw [hsq, eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm,
    ← volume_plane.lintegral_comp (hg.continuous.measurable.enorm.pow_const 2),
    ← volume_plane.lintegral_comp (hm 0), ← volume_plane.lintegral_comp (hm 1),
    Measure.volume_eq_prod, mul_comm]
  change _ ≤ (∫⁻ z, D 1 z ∂volume.prod volume) * ∫⁻ z, D 0 z ∂volume.prod volume
  rw [lintegral_prod _ (hD 1).aemeasurable, lintegral_prod_symm _ (hD 0).aemeasurable,
    ← lintegral_prod_mul (hD 1).lintegral_prod_right'.aemeasurable
      (hD 0).lintegral_prod_left'.aemeasurable]
  apply lintegral_mono
  rintro ⟨x,y⟩
  dsimp only
  rw [pow_two]
  apply mul_le_mul'
  · refine planar_line hg (l := fun t => plane (x,t)) (i := 1) (by fun_prop) ?_ ?_ y
    · exact HasCompactSupport.of_support_subset_isCompact (hs.image continuous_snd)
        fun t ht => ⟨(x,t), subset_tsupport (g ∘ plane) ht, rfl⟩
    · intro t
      rw [← axes.2]
      exact plane.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  · refine planar_line hg (l := fun t => plane (t,y)) (i := 0) (by fun_prop) ?_ ?_ x
    · exact HasCompactSupport.of_support_subset_isCompact (hs.image continuous_fst)
        fun t ht => ⟨(t,y), subset_tsupport (g ∘ plane) ht, rfl⟩
    · intro t
      rw [← axes.1]
      exact plane.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

/-- The derivative norm is the Euclidean gradient length by `fderiv_euclidean_norm`. -/
theorem planar_one (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) :
    MemLp g 2 volume ∧ MemLp (fderiv ℝ g) 1 volume ∧
      eLpNorm g 2 volume ≤ eLpNorm (fderiv ℝ g) 1 volume := by
  have hb (i : Fin 2) :
      eLpNorm (fun z => fderiv ℝ g z (axis i)) 1 volume ≤ eLpNorm (fderiv ℝ g) 1 volume :=
    eLpNorm_mono fun z => by simpa using (fderiv ℝ g z).le_opNorm (axis i)
  refine ⟨hg.continuous.memLp_of_hasCompactSupport hk,
    (hg.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hk.fderiv ℝ), ?_⟩
  apply (ENNReal.pow_le_pow_left_iff (two_ne_zero : (2:ℕ) ≠ 0)).mp
  exact (planar_product hg hk).trans ((mul_le_mul' (hb 0) (hb 1)).trans_eq (pow_two _).symm)

theorem planar_one_lpNorm (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) :
    lpNorm g 2 volume ≤ lpNorm (fderiv ℝ g) 1 volume := by
  obtain ⟨hl, hr, h⟩ := planar_one hg hk
  rw [← toReal_eLpNorm hl.1, ← toReal_eLpNorm hr.1]
  exact ENNReal.toReal_mono hr.2.ne h

end Curvature.Optical
