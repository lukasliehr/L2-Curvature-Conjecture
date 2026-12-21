import Curvature.Analysis.Partition
import Curvature.Einstein.State.Commutator.Calculus
import Curvature.Measure.Mollifier.Weak

/-!
# Uniform derivatives of the cutoff on an expanding end

Step 1 of `st:fe001-1:waves`. The two transition regions are disjoint.
Use the difference of the two increasing cutoffs, which equals the
product in the stated construction. Each derivative of positive order
gains one inverse power of the spatial weight.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.EndWaves.Truncation

open Weighted (Index degree weight weight_pos weight_ge_one exterior)
open Mixed (derivs)
open Sobolev (axis)
open Iteration.Commutator (smooth_jet jet_sub)

variable {s R : ℝ} {x : SpatialVector}

def inner (s : ℝ) : SpatialVector → ℝ := radialCutoff (s+2) (s+3)
def profile : SpatialVector → ℝ := radialCutoff 1 2
def outer (R : ℝ) (x : SpatialVector) := profile (R⁻¹ • x)
def cutoff (s R : ℝ) (x : SpatialVector) := inner s x - outer R x

theorem inner_props (hs : 1 < s) :
    ContDiff ℝ ∞ (inner s) ∧ (∀ x, inner s x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, ‖x‖ ≤ s+2 → inner s x = 0) ∧ (∀ x, s+3 ≤ ‖x‖ → inner s x = 1) :=
  radialCutoff_properties (by linarith) (by linarith)

theorem profile_props : ContDiff ℝ ∞ profile ∧ (∀ x, profile x ∈ Icc (0:ℝ) 1) ∧
    (∀ x, ‖x‖ ≤ 1 → profile x = 0) ∧ (∀ x, 2 ≤ ‖x‖ → profile x = 1) :=
  radialCutoff_properties (by norm_num) (by norm_num)

theorem outer_smooth (R : ℝ) : ContDiff ℝ ∞ (outer R) :=
  profile_props.1.comp (f := fun x => R⁻¹ • x) (by fun_prop)

theorem cutoff_smooth (hs : 1 < s) (R : ℝ) : ContDiff ℝ ∞ (cutoff s R) :=
  (inner_props hs).1.sub (outer_smooth R)

theorem outer_zero (hR : 0 < R) (hx : ‖x‖ ≤ R) : outer R x = 0 := by
  apply profile_props.2.2.1
  rwa [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),inv_mul_le_iff₀ hR,mul_one]

theorem outer_one (hR : 0 < R) (hx : 2*R ≤ ‖x‖) : outer R x = 1 := by
  apply profile_props.2.2.2
  rwa [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),le_inv_mul_iff₀ hR,mul_comm R]

variable (hs : 1 < s) (hR : s+3+20 < R)
include hs hR

theorem cutoff_product (x : SpatialVector) : cutoff s R x = inner s x * (1 - outer R x) := by
  unfold cutoff
  rcases le_total ‖x‖ R with hx|hx
  · rw [outer_zero (by linarith) hx,sub_zero,sub_zero,mul_one]
  rw [(inner_props hs).2.2.2 _ (by linarith),one_mul]

theorem cutoff_range (x : SpatialVector) : cutoff s R x ∈ Icc (0:ℝ) 1 := by
  rw [cutoff_product hs hR]
  have hi := (inner_props hs).2.1 x
  have ho : outer R x ∈ Icc (0:ℝ) 1 := profile_props.2.1 _
  exact ⟨mul_nonneg hi.1 (sub_nonneg.mpr ho.2),
    (mul_le_of_le_one_right hi.1 (sub_le_self _ ho.1)).trans hi.2⟩

theorem cutoff_zero (hx : ‖x‖ ≤ s+2) : cutoff s R x = 0 := by
  rw [cutoff_product hs hR,(inner_props hs).2.2.1 _ hx,zero_mul]

theorem cutoff_one (hx : s+3 ≤ ‖x‖) (hx' : ‖x‖ ≤ R) : cutoff s R x = 1 := by
  rw [cutoff,(inner_props hs).2.2.2 _ hx,outer_zero (by linarith) hx',sub_zero]

theorem cutoff_off (hx : 2*R ≤ ‖x‖) : cutoff s R x = 0 := by
  rw [cutoff_product hs hR,outer_one (by linarith) hx,sub_self,mul_zero]

omit hs hR in
theorem jet_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpatialVector → E} {c : E} (he : f =ᶠ[𝓝 x] fun _ => c) {α : Index} (hα : α ≠ 0) :
    derivs axis α f x = 0 := by
  rw [Mixed.derivs_axis,(Sobolev.directional_congr he _).eq_of_nhds]
  have hn : (Sobolev.coordinateDirections α).length ≠ 0 := by
    rw [Sobolev.coordinateDirections_length]
    exact mt Weighted.degree_eq_zero.mp hα
  have hz (v : SpatialVector) (l : List SpatialVector) :
      Sobolev.directional (v::l) (fun _ : SpatialVector => c) = fun _ => 0 := by
    induction l generalizing v with
    | nil => simp [Sobolev.directional]
    | cons w l ih =>
      funext y
      rw [Sobolev.directional,ih w]
      simp
  cases h : Sobolev.coordinateDirections α with
  | nil => exact False.elim (hn (by rw [h]; rfl))
  | cons v l => rw [hz]

omit hs hR in
private theorem jet_bound {f : SpatialVector → ℝ} {b : ℝ} (hf : ContDiff ℝ ∞ f)
    (ho : ∀ x, b ≤ ‖x‖ → f x = 1) {α : Index} (hα : α ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, weight x * ‖derivs axis α f x‖ ≤ C := by
  have hc := Weighted.weight_smooth.continuous.mul (smooth_jet hf α).continuous.norm
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:SpatialVector) b).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  rcases le_or_gt ‖x‖ b with hx|hx
  · exact (Real.le_norm_self _).trans ((hC x (by simpa using hx)).trans (le_max_left _ _))
  have he : f =ᶠ[𝓝 x] fun _ => 1 :=
    ((exterior b).isOpen.eventually_mem hx).mono fun y hy => ho y (le_of_lt hy)
  rw [jet_const he hα,norm_zero,mul_zero]
  exact le_max_right _ _

omit hs hR in
private theorem outer_bound {α : Index} (hα : α ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x, weight x * ‖derivs axis α (outer R) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := jet_bound profile_props.1 profile_props.2.2.2 hα
  refine ⟨C,hC,fun R hr x => ?_⟩
  have hr' := zero_lt_one.trans_le hr
  have he : derivs axis α (outer R) x = R⁻¹ ^ degree α * derivs axis α profile (R⁻¹ • x) := by
    rw [Mixed.derivs_axis,Mixed.derivs_axis]
    simpa only [zero_add,Sobolev.coordinateDirections_length,degree] using!
      congrFun (Sobolev.directional_affine profile_props.1 (Sobolev.coordinateDirections α) 0 R⁻¹) x
  have hi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hw : weight x * R⁻¹ ≤ weight (R⁻¹ • x) := by
    apply le_of_sq_le_sq _ (weight_pos _).le
    rw [mul_pow,Weighted.weight,Weighted.weight,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    nlinarith [pow_le_one₀ (by positivity) hi (n := 2)]
  have hp : R⁻¹ ^ degree α ≤ R⁻¹ := by
    simpa using pow_le_of_le_one (by positivity : 0 ≤ R⁻¹) hi
      (mt Weighted.degree_eq_zero.mp hα)
  rw [he,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹ ^ degree α),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hp (weight_pos x).le).trans hw)
    (norm_nonneg _)).trans (h _)

omit hR in
theorem positive_derivative {α : Index} (hα : α ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, s+3+20 < R → ∀ x,
      weight x * ‖derivs axis α (cutoff s R) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := jet_bound (inner_props hs).1 (inner_props hs).2.2.2 hα
  obtain ⟨D,hD,h'⟩ := outer_bound hα
  refine ⟨C+D,add_nonneg hC hD,fun R hr x => ?_⟩
  rw [show cutoff s R = fun y => inner s y - outer R y from rfl,
    jet_sub (inner_props hs).1 (outer_smooth R)]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos x).le).trans
    ((mul_add _ _ _).trans_le (add_le_add (h x) (h' R (by linarith) x)))

omit hR in
theorem derivative (α : Index) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, s+3+20 < R → ∀ x, ‖derivs axis α (cutoff s R) x‖ ≤ C := by
  by_cases hα : α = 0
  · refine ⟨1,zero_le_one,fun R hr x => ?_⟩
    rw [hα,Mixed.derivs_zero,Real.norm_of_nonneg (cutoff_range hs hr x).1]
    exact (cutoff_range hs hr x).2
  obtain ⟨C,hC,h⟩ := positive_derivative hs hα
  exact ⟨C,hC,fun R hr x =>
    (le_mul_of_one_le_left (norm_nonneg _) (weight_ge_one x)).trans (h R hr x)⟩

end Curvature.Einstein.EndWaves.Truncation
