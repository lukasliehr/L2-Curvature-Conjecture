import Curvature.Elliptic.WindowEnergy
import Curvature.Elliptic.GradientEstimates
import Curvature.Elliptic.Space.Approximation
import Curvature.Measure.TestConvolution
import Curvature.Sobolev.LocalSmoothness
import Curvature.Harmonic.Finish.Energy.Norms

/-!
# Smooth energy corrections

In `st:fd019-3:finish-chart`, solve in the homogeneous energy space
before imposing higher regularity. At each fixed coefficient all its
positive derivatives are bounded by compact support. No bound at
these orders is used uniformly over the sequence.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic.Finish.Energy
open Sobolev
open Elliptic (Point Index Field Mat DotH1)
open Elliptic.QuotientEnergy Elliptic.GradientEstimates
open Elliptic.DifferenceQuotient (matrixAction)

variable {q : X → Mat} {P : X → X} {v : DotH1 ℝ ℝ}

theorem matrix_sub_one (A : Mat) (z : X) :
    euclideanOperator (A - 1) z = euclideanOperator A z - z := by
  change matrixAction 3 (A-1) z = _
  rw [map_sub,sub_apply]
  exact congrArg (euclideanOperator A z - ·) (euclideanOperator_one z)

theorem close_bounds {A : Mat} (h : ‖A - 1‖ ≤ 1/2) (z : X) :
    1/2 * ‖z‖ ^ 2 ≤ ⟪euclideanOperator A z,z⟫ ∧
      ⟪euclideanOperator A z,z⟫ ≤ 3/2 * ‖z‖ ^ 2 := by
  have he := (abs_real_inner_le_norm (euclideanOperator (A - 1) z) z).trans
    (mul_le_mul_of_nonneg_right ((euclideanOperator _).le_of_opNorm_le
      ((opNorm_le_frobenius _).trans h) z) (norm_nonneg _))
  rw [matrix_sub_one,inner_sub_left,real_inner_self_eq_norm_sq,abs_le] at he
  constructor <;> nlinarith [he.1,he.2]

theorem bounds (hq : ContDiff ℝ ∞ q) (hs : ∀ x, (q x).IsSymm) (hb : ∀ x, ‖q x - 1‖ ≤ 1/2) :
    Elliptic.WindowEnergy.Bounds q (1/2) (3/2) := by
  refine ⟨hq.continuous.aestronglyMeasurable,by norm_num,by norm_num,.of_forall hs,
    .of_forall fun x z => (close_bounds (hb x) z).1,.of_forall fun x => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact Elliptic.DifferenceQuotient.matrix_bound (hs x) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (close_bounds (hb x))

private theorem directional_sub_one (v : X) (vs : List X) (q : X → Mat) :
    directional (v :: vs) (q - 1) = directional (v :: vs) q := by
  induction vs generalizing v with
  | nil =>
    funext x
    exact DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (x := x) (f := q) 1) v
  | cons w vs ih =>
    rw [directional, ih w]
    rfl

theorem coefficients (hq : ContDiff ℝ ∞ q) (hs : ∀ x, (q x).IsSymm)
    (hb : ∀ x, ‖q x - 1‖ ≤ 1/2) (hk : HasCompactSupport (q - 1)) (m : ℕ) :
    Coefficients q (1/2) (3/2) m := by
  refine ⟨hq,hs,by norm_num,by norm_num,fun x => close_bounds (hb x),fun β hn _ => ?_⟩
  rw [Mixed.derivs_axis]
  have hne : coordinateDirections β ≠ [] := by
    intro he
    have h := coordinateDirections_length β
    rw [he,List.length_nil] at h
    exact hn (Weighted.degree_eq_zero.mp h.symm)
  obtain ⟨v,l,he⟩ := List.exists_cons_of_ne_nil hne
  rw [he, ← directional_sub_one]
  have hq' : ContDiff ℝ ∞ (q - 1) := hq.sub contDiff_const
  exact (directional_contDiff hq' _).continuous.memLp_of_hasCompactSupport
    (compact_directional hq' hk _)

theorem smooth_weak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : ContDiff ℝ ∞ f) (vs : List X) :
    HasWeakDeriv volume ⊤ vs f (directional vs f) :=
  directional_weak (m := vs.length)
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn le_rfl

theorem compact_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hm : MemLp f 2 volume) (m : ℕ) : HasL2Partials m (hm.toLp f) := by
  intro α _
  have hD : MemLp (directional (coordinateDirections α) f) 2 volume :=
    (directional_contDiff hf _).continuous.memLp_of_hasCompactSupport (compact_directional hf hk _)
  exact ⟨hD.toLp _, (smooth_weak hf _).congr (ae_restrict_of_ae hm.coeFn_toLp.symm)
    (ae_restrict_of_ae hD.coeFn_toLp.symm)⟩

theorem all_orders (h : ∀ m, Coefficients q (1/2) (3/2) m)
    (he : Equation q v.gradient 0 P) (hP : ContDiff ℝ ∞ P) (hk : HasCompactSupport P) :
    ∀ m, HasL2Partials m v.gradient := by
  have hF : MemLp P 2 volume := hP.continuous.memLp_of_hasCompactSupport hk
  have h₀ : MemLp (0 : X → ℝ) 2 volume := MemLp.zero
  have hq := equation_congr he EventuallyEq.rfl h₀.coeFn_toLp.symm hF.coeFn_toLp.symm
  intro m
  have hh := (gradient_estimates (u := v) (h m) hq
    (compact_partials contDiff_zero_fun HasCompactSupport.zero h₀ m) (compact_partials hP hk hF (m+1))).1
  exact fun α ha => hh α (mem_indices.mpr ((mem_indices.mp ha).trans (Nat.le_succ m)))

theorem derivative_energy (hv : ∀ m, HasL2Partials m v.gradient) (α : MultiIndex 3) :
    ∃ w : DotH1 ℝ ℝ, HasWeakPartial ⊤ α v.value w.value ∧
      jet v.gradient α =ᵐ[volume] w.gradient :=
  order_energy (D := jet v.gradient) (fun _ => jet_mem (hv _)) (fun _ => jet_weak (hv _))

private theorem value_local (v : DotH1 ℝ ℝ) : LocalSquare ⊤ ⇑v.value := by
  intro K _ hk
  letI : IsFiniteMeasure ((volume : Measure X).restrict K) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  exact ((Lp.memLp v.value).restrict K).mono_exponent (by norm_num)

theorem representative (hv : ∀ m, HasL2Partials m v.gradient) :
    ∃ u : X → ℝ, ContDiff ℝ ∞ u ∧ u =ᵐ[volume] v.value ∧
      classicalGradient u =ᵐ[volume] v.gradient := by
  have hd : AllLocalPartials ⊤ ⇑v.value := by
    intro α
    obtain ⟨w,hw,_⟩ := derivative_energy hv α
    exact ⟨w.value,value_local w,hw⟩
  obtain ⟨u,hu,he,_⟩ := local_smoothness_total (value_local v) hd
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at he
  have hs := contDiffOn_univ.mp hu
  have hG := (Elliptic.classical_weak_gradient hs).unique
    (Elliptic.WeakGradient.congr_top v.weak he.symm EventuallyEq.rfl)
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hG
  exact ⟨u,hs,he,hG⟩

end Curvature.Harmonic.Finish.Energy
