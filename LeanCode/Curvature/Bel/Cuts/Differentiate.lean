import Curvature.Bel.Cuts.Strip
import Curvature.Bel.Cuts.Divergence

/-!
# Differentiating a cutoff near the cut

The defining functions are smooth only near their nonpositive
sublevels. Outside the smooth domain the corresponding factor is
locally constant. Compact localization kills the derivative of
the auxiliary cutoff simultaneously for every point of the chart.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cuts.Cutoff

variable {ι : Type*} [Fintype ι] {d : Data ι} (C : Cutoff d) (i : ι) (m : ℕ)
    {x : ChartPoint}

theorem factor_locally_one (hx : x ∈ d.U) (hn : x ∉ d.W i) :
    C.factor i m =ᶠ[𝓝 x] fun _ => 1 := by
  have hp : 0 < d.f i x := lt_of_not_ge (fun h => hn (d.nonpos i x hx h))
  exact (((d.continuous i).continuousAt (d.openU.mem_nhds hx)).eventually
    (lt_mem_nhds hp)).mono fun _ hy => C.factor_one i m (le_of_lt hy)

theorem smooth_factor : ContDiffOn ℝ ∞ (C.factor i m) d.U := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hw : x ∈ d.W i
  · have hh := (d.smooth i).contDiffAt ((d.openW i).mem_nhds hw)
    exact C.profile.smooth.comp_contDiffAt x (hh.div_const _)
  · exact contDiffAt_const.congr_of_eventuallyEq (C.factor_locally_one i m hx hw)

theorem factor_derivative (hx : x ∈ d.U) (v : ChartPoint) :
    fderiv ℝ (C.factor i m) x v =
      (deriv C.profile.θ (d.f i x / width d.S i m) / width d.S i m) * fderiv ℝ (d.f i) x v := by
  by_cases hw : x ∈ d.W i
  · have hh := ((d.smooth i).contDiffAt ((d.openW i).mem_nhds hw)).differentiableAt (by simp)
    let f := fun y => d.f i y / width d.S i m
    have hf : DifferentiableAt ℝ f x := by
      simp only [f,div_eq_mul_inv]
      exact hh.mul_const _
    have he := ((C.profile.smooth.differentiable (by simp) (f x)).hasDerivAt.comp_hasFDerivAt
      x hf.hasFDerivAt).fderiv
    change fderiv ℝ (C.profile.θ ∘ f) x v = _
    rw [he,smul_apply,smul_eq_mul]
    simp only [f,div_eq_mul_inv,fderiv_mul_const hh,smul_apply,smul_eq_mul]
    ring
  · rw [(C.factor_locally_one i m hx hw).fderiv_eq,
      C.deriv_vanish i m hx (mt (@strip_sub _ _ d i m x) hw)]
    simp

private theorem product_smooth (s : Finset ι) :
    ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s, C.factor i m x) d.U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (C.smooth_factor j m).mul ih

theorem smooth_A : ContDiffOn ℝ ∞ (C.A m) d.U :=
  C.smooth.mul (C.product_smooth m Finset.univ)

theorem aux_zero :
    ∀ᶠ m in atTop, ∀ x ∈ d.U, ∀ v, (∏ i, C.factor i m x) * fderiv ℝ C.χ x v = 0 := by
  let W := interior {x | C.χ x = 1}
  have hw : {x ∈ tsupport C.χ | ∀ i ∈ (univ : Set ι), 0 ≤ d.f i x} ⊆ W := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr (C.near x ⟨C.sub hx.1,fun i => hx.2 i trivial⟩)
  have he := localization C.compact C.sub d.continuous (width_zero d.S) isOpen_interior hw
  filter_upwards [he] with n hn
  intro y _ v
  by_cases hk : y ∈ tsupport C.χ
  · by_cases hf : ∀ i, -width d.S i n ≤ d.f i y
    · have h : C.χ =ᶠ[𝓝 y] fun _ => 1 :=
        mem_interior_iff_mem_nhds.mp (hn ⟨hk,fun i _ => hf i⟩)
      rw [h.fderiv_eq]
      simp
    · push Not at hf
      obtain ⟨j,hj⟩ := hf
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (C.factor_zero j n hj.le),zero_mul]
  · rw [(notMem_tsupport_iff_eventuallyEq.mp hk).fderiv_eq]
    simp

theorem derivative_A (V : ChartPoint → ChartPoint) :
    ∀ᶠ m in atTop, ∀ x ∈ d.U, fderiv ℝ (C.A m) x (V x) =
      -(∑ i, C.term i m (fun y => -d.action i V y) x) := by
  classical
  filter_upwards [C.aux_zero] with n hn
  intro y hy
  let F (i : ι) := C.factor i n
  have hd (i : ι) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (F i) y :=
    ((C.smooth_factor i n).contDiffAt (d.openU.mem_nhds hy)).differentiableAt (by simp)
  have hp := ((C.product_smooth n Finset.univ).contDiffAt (d.openU.mem_nhds hy)).differentiableAt
    (by simp)
  have hc := (C.smooth.contDiffAt (d.openU.mem_nhds hy)).differentiableAt (by simp)
  have he := fderiv_finsetProd (u := Finset.univ) (g := F) hd
  change fderiv ℝ (C.χ * (fun z => ∏ i, C.factor i n z)) y (V y) = _
  rw [fderiv_mul hc hp,add_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,hn y hy,add_zero]
  dsimp only [F] at he
  rw [he,sum_apply,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply,smul_eq_mul,C.factor_derivative j n hy,term,multiplier,
    Data.action]
  ring

end Curvature.Bel.Cuts.Cutoff
