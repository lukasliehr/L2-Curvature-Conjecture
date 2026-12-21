import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Curvature.Fourier.HyperplaneTrace.Slices
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Compact tests as bounded continuous vertical functions

For `st:fourier:graph-trace`, keep the entire function of height
before choosing a graph. Taking the supremum along each line
therefore gives estimates uniform over all Borel graphs.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real ContDiff Topology Distributions BoundedContinuousFunction RealInnerProductSpace
noncomputable section

namespace Curvature.Fourier.GraphTrace
open Sobolev (L2Class Domain Hs axis classicalGradient)
open HyperplaneTrace (Test Model time function smooth vertical compact vertical_deriv)
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def line (φ : Test (1+d) E) (y : Domain d) : ℝ →ᵇ E where
  toFun t := function φ (t,y)
  continuous_toFun := (smooth φ).continuous.comp (continuous_id.prodMk continuous_const)
  map_bounded' := by
    obtain ⟨C,hC⟩ := (compact φ).exists_bound_of_continuous (smooth φ).continuous
    exact ⟨2*C,BoundedContinuousFunction.dist_le_two_norm' fun t => hC (t,y)⟩

theorem line_apply (φ : Test (1+d) E) (y : Domain d) (t : ℝ) :
    line φ y t = function φ (t,y) := rfl

theorem line_compact (φ : Test (1+d) E) : HasCompactSupport (line φ) := by
  refine HasCompactSupport.intro ((compact φ).image continuous_snd) fun y hy => ?_
  ext t
  exact image_eq_zero_of_notMem_tsupport (f := function φ) (x := (t,y)) (fun h => hy ⟨(t,y),h,rfl⟩)

theorem line_continuous (φ : Test (1+d) E) : Continuous (line φ) := by
  have hc := (compact φ).uniformContinuous_of_continuous (smooth φ).continuous
  refine Metric.continuous_iff.mpr fun y ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hc (ε/2) (by positivity)
  refine ⟨δ,hδ,fun z hz => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro t
  exact (hd (a := (t,z)) (b := (t,y)) (by simp [Prod.dist_eq,hz])).le

theorem line_mem (φ : Test (1+d) E) (p : ℝ≥0∞) : MemLp (line φ) p volume :=
  (line_continuous φ).memLp_of_hasCompactSupport (line_compact φ)

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

def testLines (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] :
    Test (1+d) E →ₗ[𝕜] L2Class d (ℝ →ᵇ E) where
  toFun φ := (line_mem φ 2).toLp _
  map_add' φ ψ := by
    apply Lp.ext
    apply (line_mem (φ+ψ) 2).coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    apply EventuallyEq.trans _ ((line_mem φ 2).coeFn_toLp.symm.add
      (line_mem ψ 2).coeFn_toLp.symm)
    exact .of_forall fun y => BoundedContinuousFunction.ext fun _ => rfl
  map_smul' c φ := by
    apply Lp.ext
    apply (line_mem (c • φ) 2).coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_smul c _).symm
    apply EventuallyEq.trans _ ((line_mem φ 2).coeFn_toLp.symm.const_smul c)
    exact .of_forall fun y => BoundedContinuousFunction.ext fun _ => rfl

private theorem two_sides {u v : ℝ → ℝ} (hc : Continuous u) (hv : Integrable v)
    (hn : ∀ t, 0 ≤ v t) (hk : HasCompactSupport u)
    (hd : ∀ s, ∃ d : ℝ, HasDerivAt u d s ∧ |d| ≤ v s) (t : ℝ) :
    2 * u t ≤ ∫ s, v s := by
  have hh {a b : ℝ} (hab : a ≤ b) : |u b - u a| ≤ ∫ s in a..b, v s := by
    rw [← Real.norm_eq_abs]
    refine norm_sub_le_integral_of_norm_deriv_le_of_le hab hc.continuousOn
      (fun x _ => (hd x).choose_spec.1.differentiableAt.differentiableWithinAt)
      (.of_forall fun x _ => ?_) hv.intervalIntegrable
    rw [(hd x).choose_spec.1.deriv,Real.norm_eq_abs]
    exact (hd x).choose_spec.2
  obtain ⟨l,hl⟩ := hk.bddBelow
  obtain ⟨r,hr⟩ := hk.bddAbove
  let a := min t l - 1
  let b := max t r + 1
  have ha : a ≤ t := by unfold a; linarith [min_le_left t l]
  have hb : t ≤ b := by unfold b; linarith [le_max_left t r]
  have h₁ := hh ha
  have h₂ := hh hb
  rw [image_eq_zero_of_notMem_tsupport (show a ∉ tsupport u from fun h =>
    (show a < l by unfold a; linarith [min_le_right t l]).not_ge (hl h))] at h₁
  rw [image_eq_zero_of_notMem_tsupport (show b ∉ tsupport u from fun h =>
    (show r < b by unfold b; linarith [le_max_right t r]).not_ge (hr h))] at h₂
  have h₃ : (∫ s in a..t, v s) + (∫ s in t..b, v s) ≤ ∫ s, v s := by
    rw [intervalIntegral.integral_add_adjacent_intervals hv.intervalIntegrable hv.intervalIntegrable,
      intervalIntegral.integral_of_le (ha.trans hb)]
    exact setIntegral_le_integral hv (.of_forall hn)
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,h₃]

section Bounds
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def integrand (φ : Test (1+d) F) (n : ℕ) (x : Domain (1+d)) :=
  ‖φ x‖^(n-1) * ‖vertical φ x‖

theorem integrable (φ : Test (1+d) F) (n : ℕ) : Integrable (integrand φ n) :=
  ((φ.continuous.norm.pow _).mul (vertical φ).continuous.norm).integrable_of_hasCompactSupport
    ((vertical φ).hasCompactSupport.norm.mul_left)

theorem line_estimate {n : ℕ} (hn : n = 2 ∨ n = 4) (φ : Test (1+d) F) (y : Domain d) :
    ‖line φ y‖^n ≤ ((n:ℝ)/2) * ∫ t, integrand φ n (prependTime d (t,y)) := by
  let u := line φ y
  let v := line (vertical φ) y
  have hu : HasCompactSupport ⇑u :=
    HasCompactSupport.intro ((compact φ).image continuous_fst) fun t ht =>
      image_eq_zero_of_notMem_tsupport (f := function φ) (x := (t,y)) (fun h => ht ⟨(t,y),h,rfl⟩)
  have hv : HasCompactSupport ⇑v :=
    HasCompactSupport.intro ((compact (vertical φ)).image continuous_fst) fun t ht =>
      image_eq_zero_of_notMem_tsupport (f := function (vertical φ)) (x := (t,y)) (fun h => ht ⟨(t,y),h,rfl⟩)
  have hi : Integrable (fun t => ‖u t‖^(n-1) * ‖v t‖) :=
    ((u.continuous.norm.pow _).mul v.continuous.norm).integrable_of_hasCompactSupport
      (hv.norm.mul_left)
  have hk : HasCompactSupport (fun t => ‖u t‖^n) :=
    hu.comp_left (g := fun z => ‖z‖^n) (by rcases hn with rfl|rfl <;> norm_num)
  have hd (t) : ∃ a : ℝ, HasDerivAt (fun s => ‖u s‖^n) a t ∧
      |a| ≤ (n:ℝ) * (‖u t‖^(n-1) * ‖v t‖) := by
    have H : HasDerivAt u (v t) t := vertical_deriv φ t y
    rcases hn with rfl|rfl
    · refine ⟨_,H.norm_sq,?_⟩
      norm_num [abs_mul]
      nlinarith only [abs_real_inner_le_norm (u t) (v t)]
    · have h₄ : (fun s => ‖u s‖^4) = (fun s => (‖u s‖^2)^2) := by ext; ring
      rw [h₄]
      refine ⟨_,H.norm_sq.pow 2,?_⟩
      norm_num [abs_mul]
      have h := abs_real_inner_le_norm (u t) (v t)
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ‖u t‖)]
  have he (t : ℝ) : ‖u t‖^n ≤ ((n:ℝ)/2) * ∫ r, ‖u r‖^(n-1)*‖v r‖ := by
    have hh := two_sides (u.continuous.norm.pow n) (hi.const_mul (n:ℝ))
      (fun _ => by positivity) hk hd t
    rw [integral_const_mul,Pi.pow_apply] at hh
    linarith
  have hp : 0 < n := by omega
  let C := ((n:ℝ)/2) * ∫ r, ‖u r‖^(n-1)*‖v r‖
  have hc : 0 ≤ C := (by positivity : 0 ≤ ‖u 0‖^n).trans (he 0)
  have hle : ‖u‖ ≤ C ^ ((n:ℝ)⁻¹) := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro t
    apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
    rw [Real.rpow_inv_natCast_pow hc hp.ne']
    exact he _
  exact (pow_le_pow_left₀ (norm_nonneg _) hle n).trans_eq
    (Real.rpow_inv_natCast_pow hc hp.ne')

theorem integrated {n : ℕ} (hn : n = 2 ∨ n = 4) (φ : Test (1+d) F) :
    (∫ y, ‖line φ y‖^n) ≤ ((n:ℝ)/2) * ∫ x, integrand φ n x := by
  have hp : MeasurePreserving (prependTime d).toHomeomorph.toMeasurableEquiv
      (volume.prod volume) volume := measurePreserving_prependTime d
  have hi : Integrable (fun z => integrand φ n (prependTime d z)) (volume.prod volume) :=
    hp.integrable_comp_of_integrable (integrable φ n)
  have ha : Integrable (fun y => ‖line φ y‖^n) :=
    ((line_continuous φ).norm.pow _).integrable_of_hasCompactSupport
      ((line_compact φ).comp_left (g := fun z => ‖z‖^n)
        (by rcases hn with rfl|rfl <;> norm_num))
  rw [← hp.integral_comp' (integrand φ n)]
  change _ ≤ _ * ∫ z, integrand φ n (prependTime d z) ∂volume.prod volume
  rw [integral_prod_symm _ hi,← integral_const_mul]
  exact integral_mono ha (hi.integral_prod_right.const_mul _) (line_estimate hn φ)

end Bounds
end Curvature.Fourier.GraphTrace
