import Curvature.Parabolic.Pointwise.Direction
import Curvature.Optical.Background.Partials
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The joint derivative through both time faces

First use continuous partial differentials on the open strip. On
a small convex parameter ball the derivative extends continuously
to the closed slab, so it differentiates the function within that
slab. The argument includes a zero-dimensional parameter space.
-/

open Set Filter MeasureTheory
open scoped Real Topology ContDiff BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic.Pointwise
open Sobolev (Domain Hs axis directional)
open CurveIntegral (extend)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {hab : a < b} {P : Set E}


omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem core_subset (a b : ℝ) (P : Set E) : core a b P ⊆ strip a b P :=
  Set.prod_mono Subset.rfl (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)

namespace Family
variable (F : Family hab P) {p : E} {t : ℝ}


theorem fibre_derivative (hp : p ∈ P) (u : ℝ × Plane) (hu : u.1 ∈ Ioo a b) :
    HasFDerivAt (fun v => F.value (p,v)) (F.fibrePart (p,u)) u := by
  let U := Ioo a b ×ˢ (univ : Set Plane)
  have hc : ContinuousOn (fun v => (p,v)) U := continuous_const.continuousOn.prodMk continuousOn_id
  have hm : MapsTo (fun v => (p,v)) U (strip a b P) :=
    fun _ hv => ⟨hp,Ioo_subset_Icc_self hv.1,hv.2⟩
  have ht (v : ℝ × Plane) (hv : v ∈ U) :
      HasFDerivAt (fun r => F.value (p,r,v.2)) (F.timePart (p,v)) v.1 := by
    have hh := (F.time_jet hp v.2).derivative 0 (by simp) _ (Ioo_subset_Icc_self hv.1)
    exact (hh.hasDerivAt (Icc_mem_nhds hv.1.1 hv.1.2)).hasFDerivAt
  exact (Optical.continuous_partials (f := fun v => F.value (p,v))
    (isOpen_Ioo.prod isOpen_univ) (F.time_continuous.comp hc hm) (F.space_continuous.comp hc hm)
    ht (fun v _ => F.spatial_diff hp v.1 v.2)).2 u ⟨hu,mem_univ _⟩

variable [FiniteDimensional ℝ E]

theorem core_derivative {z : Point E} (hz : z ∈ core a b P) :
    HasFDerivAt F.value (F.full z) z :=
  (Optical.continuous_partials (f := F.value) F.core_open
    (F.param_continuous.mono (core_subset ..)) (F.fibre_continuous.mono (core_subset ..))
    (fun p hp => F.param_diff hp.1 p.2.1 p.2.2)
    (fun p hp => F.fibre_derivative hp.1 p.2 hp.2.1)).2 z hz

theorem derivative {z : Point E} (hz : z ∈ strip a b P) :
    HasFDerivWithinAt F.value (F.full z) (strip a b P) z := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (F.open_set.mem_nhds hz.1)
  let U := core a b (Metric.ball z.1 r)
  have ho : IsOpen U := Metric.isOpen_ball.prod (isOpen_Ioo.prod isOpen_univ)
  have hc : Convex ℝ U := (convex_ball _ _).prod ((convex_Ioo _ _).prod convex_univ)
  have hi : U ⊆ core a b P := Set.prod_mono (Metric.ball_subset_closedBall.trans h) Subset.rfl
  have he : closure U = strip a b (Metric.closedBall z.1 r) := by
    unfold U core strip
    rw [closure_prod_eq,closure_prod_eq,closure_ball _ hr.ne',closure_Ioo hab.ne,closure_univ]
  have hs : closure U ⊆ strip a b P := he.symm ▸ Set.prod_mono h Subset.rfl
  have hu : U ⊆ strip a b P := subset_closure.trans hs
  have hm : closure U ∈ 𝓝[strip a b P] z := by
    rw [he]
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt (Metric.closedBall_mem_nhds z.1 hr))]
      with y hy hy' using ⟨hy',hy.2⟩
  refine HasFDerivWithinAt.mono_of_mem_nhdsWithin ?_ hm
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (F.core_derivative (hi hy)).differentiableAt.differentiableWithinAt) hc ho
    (fun y hy => (F.value_continuous y (hs hy)).mono hu) ?_
  exact (show Tendsto F.full (𝓝[U] z) (𝓝 (F.full z)) from
    (F.full_continuous z hz).mono hu).congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy using (F.core_derivative (hi hy)).fderiv.symm)

theorem full_eq {z : Point E} (hz : z ∈ strip a b P) :
    fderivWithin ℝ F.value (strip a b P) z = F.full z :=
  (F.derivative hz).fderivWithin (F.unique z hz)

theorem smooth_order (n : ℕ) : ContDiffOn ℝ n F.value (strip a b P) := by
  induction n generalizing F with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using F.value_continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin F.unique]
    exact ⟨fun _ hz => (F.derivative hz).differentiableWithinAt,by simp,
      (F.full_regularity n ih).congr fun _ hz => F.full_eq hz⟩

theorem joint : ContDiffOn ℝ ∞ F.value (strip a b P) :=
  contDiffOn_infty.mpr F.smooth_order

end Family
end Curvature.Parabolic.Pointwise
