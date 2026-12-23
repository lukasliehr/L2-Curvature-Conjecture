import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrating coordinate derivatives in a half-space or full space

Lemma `st:fm032-2:coordinate-flux`. The first coordinate ranges over ℝ, `[0,∞)` or `(-∞,0]`. The
map is continuously differentiable up to the boundary and vanishes off a compact set. The
tangential derivatives integrate to zero on every slice, the normal one gives the trace.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Coarea

/-- The three ranges of the first coordinate. -/
inductive HalfLine
  | full
  | right
  | left

namespace HalfLine

/-- The closed set of values of the first coordinate. -/
def set : HalfLine → Set ℝ
  | full => univ
  | right => Ici 0
  | left => Iic 0

/-- The factor of the trace. -/
def sign : HalfLine → ℝ
  | full => 0
  | right => -1
  | left => 1

theorem closed : ∀ B : HalfLine, IsClosed B.set
  | full => isClosed_univ
  | right => isClosed_Ici
  | left => isClosed_Iic

theorem convex : ∀ B : HalfLine, Convex ℝ B.set
  | full => convex_univ
  | right => convex_Ici 0
  | left => convex_Iic 0

theorem interior_nonempty : ∀ B : HalfLine, (interior B.set).Nonempty
  | full => ⟨0,by simp [set]⟩
  | right => ⟨1,by simp [set]⟩
  | left => ⟨-1,by simp [set]⟩

theorem uniqueDiff (B : HalfLine) : UniqueDiffOn ℝ B.set :=
  uniqueDiffOn_convex B.convex B.interior_nonempty

end HalfLine

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
    [BorelSpace Y] {B : HalfLine} {f : ℝ × Y → F} {K : Set (ℝ × Y)}

omit [CompleteSpace F] in
/-- The derivative of a compactly supported function has integral zero. -/
theorem compact_derivative {g : Y → F} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (w : Y) :
    ∫ y, fderiv ℝ g y w = 0 := by
  obtain ⟨R,hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0:Y) := ⟨|R|+1,|R|+2,by positivity,by linarith⟩
  have h₁ {y : Y} (hy : y ∈ tsupport g) : y ∈ Metric.ball (0:Y) (|R|+1) := by
    have h := mem_closedBall_zero_iff.mp (hR hy)
    exact mem_ball_zero_iff.mpr (by linarith [le_abs_self R])
  have hd (y : Y) : χ y • fderiv ℝ g y w = fderiv ℝ g y w := by
    by_cases hy : y ∈ tsupport g
    · rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (h₁ hy)),one_smul]
    · rw [fderiv_of_notMem_tsupport ℝ hy,zero_apply,smul_zero]
  have hz (y : Y) : fderiv ℝ χ y w • g y = 0 := by
    by_cases hy : y ∈ tsupport g
    · have h : (χ : Y → ℝ) =ᶠ[𝓝 y] fun _ => 1 := χ.eventuallyEq_one_of_mem_ball (h₁ hy)
      rw [h.fderiv_eq]
      simp
    · rw [image_eq_zero_of_notMem_tsupport hy,smul_zero]
  have hc : Continuous fun y => fderiv ℝ g y w :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable fun y => fderiv ℝ g y w :=
    hc.integrable_of_hasCompactSupport (hs.fderiv_apply (𝕜 := ℝ) w)
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure Y))
    (f := χ) (g := g) (v := w) (by simp only [hz]; exact integrable_zero _ _ _)
    (by simpa only [hd] using hi)
    ((χ.continuous.smul hg.continuous).integrable_of_hasCompactSupport hs.smul_left)
    (fun _ _ => (χ.contDiff (n := 1)).differentiable_one _) fun _ _ => hg.differentiable (by simp) _
  simpa only [hd,hz,integral_zero,neg_zero] using h

section Derivative

variable (hf : ContDiffOn ℝ 1 f (B.set ×ˢ univ)) (hK : IsCompact K)
    (h₀ : ∀ p ∈ B.set ×ˢ (univ : Set Y), p ∉ K → f p = 0)

omit [CompleteSpace F] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  [InnerProductSpace ℝ Y] in
theorem halfSpace_closed [NormedSpace ℝ Y] : IsClosed (B.set ×ˢ (univ : Set Y)) :=
  B.closed.prod isClosed_univ

include hK h₀ in
omit [CompleteSpace F] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
/-- Off the compact set the derivative vanishes too. -/
theorem derivative_zero {p : ℝ × Y} (hp : p ∈ B.set ×ˢ (univ : Set Y)) (hpK : p ∉ K) :
    fderivWithin ℝ f (B.set ×ˢ univ) p = 0 := by
  have h : f =ᶠ[𝓝[B.set ×ˢ univ] p] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds hpK)] with q hq hqK using h₀ q hq hqK
  rw [h.fderivWithin_eq (h₀ p hp hpK)]
  simp

include hf in
omit [CompleteSpace F] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem derivative_continuous (v : ℝ × Y) : ContinuousOn
    (fun p => fderivWithin ℝ f (B.set ×ˢ univ) p v) (B.set ×ˢ univ) :=
  (hf.continuousOn_fderivWithin (B.uniqueDiff.prod uniqueDiffOn_univ) le_rfl).clm_apply
    continuousOn_const

include hf hK h₀ in
omit [CompleteSpace F] in
/-- Every directional derivative is integrable for the restricted product measure. -/
theorem derivative_integrable (v : ℝ × Y) : Integrable
    (fun p => fderivWithin ℝ f (B.set ×ˢ univ) p v)
      ((volume.restrict B.set).prod (volume : Measure Y)) := by
  have hr : (volume.restrict B.set).prod (volume : Measure Y) =
      (volume.prod volume).restrict (B.set ×ˢ univ) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [hr]
  have hc : IsCompact (K ∩ B.set ×ˢ (univ : Set Y)) := hK.inter_right halfSpace_closed
  have h₁ : IntegrableOn (fun p => fderivWithin ℝ f (B.set ×ˢ univ) p v)
      (K ∩ B.set ×ˢ univ) (volume.prod volume) :=
    ((derivative_continuous hf v).mono inter_subset_right).integrableOn_compact hc
  refine h₁.of_forall_sdiff_eq_zero halfSpace_closed.measurableSet fun p hp => ?_
  rw [derivative_zero hK h₀ hp.1 fun h => hp.2 ⟨h,hp.1⟩]
  rfl

omit [CompleteSpace F] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
include hf in
theorem slice_deriv {z : ℝ} (hz : z ∈ B.set) (y : Y) : HasFDerivAt (fun y => f (z,y))
    ((fderivWithin ℝ f (B.set ×ˢ univ) (z,y)).comp (ContinuousLinearMap.inr ℝ ℝ Y)) y := by
  have h := ((hf.differentiableOn (by simp)) (z,y) ⟨hz,mem_univ _⟩).hasFDerivWithinAt
  have h₁ := h.comp (s := univ) y (hasFDerivAt_prodMk_right z y).hasFDerivWithinAt
    fun w _ => ⟨hz,mem_univ _⟩
  exact h₁.hasFDerivAt univ_mem

omit [CompleteSpace F] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
include hf in
theorem normal_deriv {z : ℝ} (hz : z ∈ B.set) (y : Y) : HasDerivWithinAt (fun r => f (r,y))
    (fderivWithin ℝ f (B.set ×ˢ univ) (z,y) (1,0)) B.set z := by
  have h := ((hf.differentiableOn (by simp)) (z,y) ⟨hz,mem_univ _⟩).hasFDerivWithinAt
  have hm : MapsTo (fun r : ℝ => (r,y)) B.set (B.set ×ˢ univ) := fun w hw => ⟨hw,mem_univ y⟩
  exact h.comp_hasDerivWithinAt z
    ((hasDerivAt_id z).prodMk (hasDerivAt_const z y)).hasDerivWithinAt hm

omit [CompleteSpace F] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
include hf in
theorem slice_continuous {z : ℝ} (hz : z ∈ B.set) : Continuous fun y => f (z,y) :=
  hf.continuousOn.comp_continuous (by fun_prop) fun y => ⟨hz,mem_univ y⟩

omit [NormedSpace ℝ F] [CompleteSpace F] [InnerProductSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ Y] in
include hK h₀ in
theorem slice_support {z : ℝ} (hz : z ∈ B.set) : HasCompactSupport fun y => f (z,y) :=
  HasCompactSupport.intro (hK.image continuous_snd) fun y hy =>
    h₀ (z,y) ⟨hz,mem_univ y⟩ fun h => hy ⟨(z,y),h,rfl⟩

include hf hK h₀ in
omit [CompleteSpace F] in
/-- The traces are integrable. -/
theorem trace_integrable {z : ℝ} (hz : z ∈ B.set) : Integrable fun y => f (z,y) :=
  (slice_continuous hf hz).integrable_of_hasCompactSupport (slice_support hK h₀ hz)

include hf hK h₀ in
omit [CompleteSpace F] in
/-- A tangential derivative has integral zero. -/
theorem tangential_flux (w : Y) : ∫ p, fderivWithin ℝ f (B.set ×ˢ univ) p (0,w)
    ∂(volume.restrict B.set).prod volume = 0 := by
  rw [integral_prod _ (derivative_integrable hf hK h₀ (0,w))]
  rw [integral_eq_zero_of_ae]
  filter_upwards [ae_restrict_mem B.closed.measurableSet] with z hz
  have hm : MapsTo (fun y : Y => (z,y)) univ (B.set ×ˢ univ) := fun y _ => ⟨hz,mem_univ y⟩
  have hc : ContDiff ℝ 1 fun y => f (z,y) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn hm)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    (compact_derivative hc (slice_support hK h₀ hz) w)
  exact (DFunLike.congr_fun (slice_deriv hf hz y).fderiv w).symm

include hf hK h₀ in
/-- The normal derivative gives the trace with the sign of the side. -/
theorem normal_flux : ∫ p, fderivWithin ℝ f (B.set ×ˢ univ) p (1,0)
    ∂(volume.restrict B.set).prod volume = B.sign • ∫ y, f (0,y) := by
  have hi := derivative_integrable hf hK h₀ (1,0)
  rw [integral_prod_symm _ hi,← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_left_ae] with y hy
  obtain ⟨R,hR⟩ := (hK.image continuous_fst).isBounded.subset_closedBall 0
  have hz {z : ℝ} (hzB : z ∈ B.set) (hzR : R < |z|) : f (z,y) = 0 :=
    h₀ _ ⟨hzB,mem_univ y⟩ fun h => by
      have := hR ⟨(z,y),h,rfl⟩
      rw [mem_closedBall_zero_iff,Real.norm_eq_abs] at this
      exact absurd this (not_le.mpr hzR)
  have hd (z : ℝ) (hz : z ∈ B.set) := normal_deriv hf hz y
  cases B with
  | full =>
    have hd' (z : ℝ) := (hd z (mem_univ z)).hasDerivAt univ_mem
    have h := integral_of_hasDerivAt_of_tendsto (m := (0:F)) (n := 0) hd'
      (by simpa [HalfLine.set] using hy) ?_ ?_
    · simpa [HalfLine.set,HalfLine.sign] using h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (-|R|)] with z h'
      exact (hz (mem_univ z) (by
        rw [abs_of_neg (by linarith [abs_nonneg R])]; linarith [le_abs_self R])).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |R|] with z h'
      exact (hz (mem_univ z) ((le_abs_self R).trans_lt (h'.trans_le (le_abs_self z)))).symm
  | right =>
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (m := (0:F))
      (hd 0 self_mem_Ici).continuousWithinAt
      (fun z hz => (hd z (Ioi_subset_Ici_self hz)).hasDerivAt (Ici_mem_nhds hz))
      (hy.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)) ?_
    · change ∫ z in Ici (0:ℝ), _ = (-1:ℝ) • _
      rw [integral_Ici_eq_integral_Ioi,h,zero_sub,neg_one_smul]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |R|] with z h'
      exact (hz (show (0:ℝ) ≤ z from (abs_nonneg R).trans h'.le)
        ((le_abs_self R).trans_lt (h'.trans_le (le_abs_self z)))).symm
  | left =>
    have h := integral_Iic_of_hasDerivAt_of_tendsto (m := (0:F))
      (hd 0 self_mem_Iic).continuousWithinAt
      (fun z hz => (hd z (Iio_subset_Iic_self hz)).hasDerivAt (Iic_mem_nhds hz)) hy ?_
    · change ∫ z in Iic (0:ℝ), _ = (1:ℝ) • _
      rw [h,sub_zero,one_smul]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (-|R|)] with z h'
      refine (hz (show z ≤ 0 by linarith [abs_nonneg R]) ?_).symm
      rw [abs_of_neg (by linarith [abs_nonneg R])]
      linarith [le_abs_self R]

end Derivative

/-- **Lemma** `st:fm032-2:coordinate-flux`. The array `A = (A⁰,…,Aᵏ)` is continuously differentiable
on `B × ℝᵏ` up to the boundary and vanishes off a compact set. All coordinate derivatives and the
traces are integrable, and the integral of `∂_z A⁰ + ∑_j ∂_{yʲ} Aʲ` is the signed trace. -/
theorem coordinate_flux {k : ℕ} (B : HalfLine) {G : Fin (k+1) → ℝ × EuclideanSpace ℝ (Fin k) → F}
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) (B.set ×ˢ univ)) {K : Set (ℝ × EuclideanSpace ℝ (Fin k))}
    (hK : IsCompact K) (h₀ : ∀ i, ∀ p ∈ B.set ×ˢ univ, p ∉ K → G i p = 0) :
    (∀ i v, Integrable (fun p => fderivWithin ℝ (G i) (B.set ×ˢ univ) p v)
      ((volume.restrict B.set).prod volume)) ∧
    (∀ i, ∀ z ∈ B.set, Integrable fun y => G i (z,y)) ∧
    ∫ p, (fderivWithin ℝ (G 0) (B.set ×ˢ univ) p (1,0) + ∑ j : Fin k,
      fderivWithin ℝ (G j.succ) (B.set ×ˢ univ) p (0,EuclideanSpace.single j 1))
        ∂(volume.restrict B.set).prod volume = B.sign • ∫ y, G 0 (0,y) := by
  have hi (i v) := derivative_integrable (hG i) hK (h₀ i) v
  refine ⟨hi,fun i z hz => trace_integrable (hG i) hK (h₀ i) hz,?_⟩
  rw [integral_add (hi 0 _) (integrable_finsetSum _ fun j _ => hi j.succ _),
    integral_finsetSum _ fun j _ => hi j.succ _,normal_flux (hG 0) hK (h₀ 0)]
  simp only [tangential_flux (hG _) hK (h₀ _),Finset.sum_const_zero,add_zero]

end Curvature.Coarea
