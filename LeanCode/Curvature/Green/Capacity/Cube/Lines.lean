import Curvature.Green.Capacity.Cube.Swap
import Curvature.Optical.Lapse.Interval

/-!
# Line increments and their integrals over two cubes

For `st:harnack:poincare`, a one-dimensional Cauchy–Schwarz
estimate on each full interval suffices. The resulting line
energies are integrated by the coordinate replacement involution.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Green.Capacity

open Harmonic (X)
open Sobolev (axis classicalGradient)

theorem integral_sq {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    (hp : 0 < μ.real univ) {f : Y → ℝ} (hf : Integrable f μ)
    (hs : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ)^2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  let m := μ.real univ
  let a := ∫ x, f x ∂μ
  have hh : 0 ≤ ∫ x, (m^2 * f x ^ 2 - (2*m*a) * f x + a^2) ∂μ := by
    refine integral_nonneg fun x => ?_
    exact (sq_nonneg (m * f x - a)).trans_eq (by ring)
  have hh' : Integrable (fun x => m^2 * f x^2 - (2*m*a) * f x) μ :=
    (hs.const_mul _).sub (hf.const_mul _)
  rw [integral_add hh' (integrable_const _),
    integral_sub (hs.const_mul _) (hf.const_mul _),integral_const_mul,
    integral_const_mul,integral_const,smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hp
  unfold m a at hh
  linarith only [hh]

theorem increment {a b s t : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (f s - f t)^2 ≤ (b-a) * ∫ v in Icc a b, g v ^ 2 := by
  have hh {u v} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
      |f v-f u| ≤ ∫ y in Icc a b, |g y| := by
    rw [← Real.norm_eq_abs,(Optical.Lapse.interval_ftc hf hg hd hu huv hv).2]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    exact setIntegral_mono_set hg.abs.integrableOn_Icc (.of_forall fun _ => abs_nonneg _)
      (Icc_subset_Icc hu hv).eventuallyLE
  have h : |f s-f t| ≤ ∫ v in Icc a b, |g v| := by
    rcases le_total t s with h|h
    · exact hh ht.1 h hs.2
    · rw [abs_sub_comm]
      exact hh hs.1 h ht.2
  have hm : (volume.restrict (Icc a b)).real univ = b-a := by
    rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal
      (sub_nonneg.mpr hab.le)]
  letI : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have he := integral_sq (hm.symm ▸ sub_pos.mpr hab) hg.abs.integrableOn_Icc
    (hg.abs.pow 2).integrableOn_Icc
  rw [hm] at he
  simp only [sq_abs] at he
  exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) h 2).trans he)

namespace Cube
variable (Q : Cube) {f : X → ℝ} {U : Set X}

def partialD (f : X → ℝ) (i : Fin 3) (x : X) := fderiv ℝ f x (axis i)

theorem partial_cont (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (i : Fin 3) :
    ContinuousOn (partialD f i) U :=
  (hf.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const

theorem line_bound (ho : IsOpen U) (hu : Q.closed ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    {z : X × X} (hz : z ∈ Q.closed ×ˢ Q.closed) (i : Fin 3) :
    (f (path i.val z) - f (path (i.val+1) z))^2 ≤
      Q.side * ∫ t, (partialD f i (line i z t)) ^ 2 ∂Q.ν i := by
  have hl : Continuous (line i z) :=
    continuous_iff_continuousAt.mpr fun t => (line_derivative _ _ t).continuousAt
  have he : MapsTo (line i z) (Q.interval i) U := fun _ h => hu (Q.line_mem hz i h)
  have hc := hf.continuousOn.comp hl.continuousOn he
  have hd := (partial_cont ho hf i).comp hl.continuousOn he
  have hh := increment (Q.left_lt_right i) hc hd (fun t ht =>
    ((hf.contDiffAt (ho.mem_nhds (he (Ioo_subset_Icc_self ht)))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t (line_derivative i z t)) (hz.1 i) (hz.2 i)
  simpa only [Function.comp_apply,line_left,line_right,right,add_sub_cancel_left] using! hh

theorem integrable_product (i : Fin 3) {g : X → ℝ} (hg : ContinuousOn g Q.closed) :
    Integrable (fun z => g (line i z.1 z.2)) (Q.productVolume i) := by
  have hh : Continuous (swap i) := (permutation i).toContinuousLinearEquiv.continuous
  rw [Q.product_volume]
  exact (hg.comp hh.fst.fst.continuousOn (fun _ hz => (Q.swap_mem i hz).1.1)).integrableOn_compact
    (Q.product_compact i)

theorem integrate_lines (i : Fin 3) {g : X → ℝ} (hg : ContinuousOn g Q.closed) :
    (∫ z, ∫ t, g (line i z t) ∂Q.ν i ∂Q.μ.prod Q.μ) =
      Q.side * (Q.side^3 * ∫ x, g x ∂Q.μ) := by
  have hi : Integrable g Q.μ := hg.integrableOn_compact Q.compact
  have hh : Integrable (fun z : X × X => g z.1) (Q.μ.prod Q.μ) := hi.comp_fst _
  erw [← integral_prod _ (Q.integrable_product i hg),Q.permute i g,productVolume,
    integral_prod _ (hh.comp_fst (Q.ν i))]
  simp only [integral_const,smul_eq_mul,Q.width]
  rw [integral_const_mul,integral_prod_symm _ hh]
  simp [integral_const,Q.mass,smul_eq_mul]

end Cube
end Curvature.Green.Capacity
