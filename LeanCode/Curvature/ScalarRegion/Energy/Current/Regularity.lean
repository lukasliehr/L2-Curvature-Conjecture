import Curvature.ScalarRegion.Energy.Current.Coordinates

/-!
# Coefficient regularity on the closed cut

For `st:fm187-1:cut-energy` use local representatives of the connection
and take all derivatives on the original slab, including at a cut of
empty interior.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel Chart

theorem Germ.diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ChartPoint} {p : ChartPoint} {Y : ChartPoint → E}
    (h : Germ S p Y) (hp : p ∈ S) : DifferentiableWithinAt ℝ Y S p := by
  obtain ⟨A,U,ho,hu,ha,he⟩ := h
  have hd := ((ha.contDiffAt (ho.mem_nhds hu)).differentiableAt
    (by simp)).differentiableWithinAt (s := S)
  exact hd.congr_of_eventuallyEq
    (by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu)]
        with y hy hy' using (he ⟨hy,hy'⟩).symm)
    (he ⟨hp,hu⟩).symm

namespace CutData

variable (R : CutData) {p : ChartPoint}

theorem D_germ (hp : p ∈ R.O) {X Y : ChartPoint → ChartPoint}
    (hY : Germ R.O p Y) (hX : Germ R.O p X) :
    Germ R.O p (fun q => Region.D R.O R.g Y q (X q)) := by
  obtain ⟨U,G,hu,hG,he⟩ := R.metric p hp
  have hh : Germ R.O p (fun q => (ContinuousLinearMap.compL ℝ ChartPoint
      (Lin ChartPoint ℝ) ChartPoint (R.g q).inverse).comp
      (koszul (fderivWithin ℝ R.g R.O q))) := by
    refine ⟨christoffel G,U,hG.isOpen,hu,hG.smooth_christoffel,fun q hq => ?_⟩
    exact ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Z =>
      (R.connection_eq hq.1 hq.2 hG he X Z).symm
  have hc := Germ.apply (Germ.apply hh hX) hY
  exact Germ.add (Germ.apply (Germ.derivative hY R.unique) hX) hc

theorem div_germ (hp : p ∈ R.O) {Y : ChartPoint → ChartPoint} (hY : Germ R.O p Y) :
    Germ R.O p (R.div Y) := by
  unfold div
  refine Germ.sum fun i => ?_
  exact Germ.apply (Germ.const (Region.basis.dualBasis i).toContinuousLinearMap)
    (R.D_germ hp hY (Germ.const _))

end CutData

namespace Frame

variable {R : CutData} (F : Frame R) {K : Type*} (Z : Field R K) {p : ChartPoint}

theorem gradient_germ {f : ChartPoint → ℝ} (hp : p ∈ R.O) (h : Germ R.O p f) :
    Germ R.O p (F.gradient f) :=
  Germ.apply (R.smooth_inverse p hp) (Germ.derivative h R.unique)

theorem continuous_source (m : K) : ContinuousOn (F.source (Z.z m)) R.Ω :=
  Germ.continuous (fun _ hp => hp.1) fun _ hp =>
    R.div_germ hp.1 (F.gradient_germ hp.1 (Z.smooth _ _ (Or.inl hp)))

theorem continuous_k (i j : Spatial) : ContinuousOn (fun p => F.k p i j) R.Ω := by
  apply Germ.continuous (S := R.O) (fun _ hp => hp.1)
  exact fun p hp => Germ.neg (Germ.apply (Germ.apply (R.smoothg p hp.1)
    (R.D_germ hp.1 (R.smoothT p hp.1) (F.smooth _ p hp.1))) (F.smooth _ p hp.1))

theorem continuous_a (i : Spatial) : ContinuousOn (fun p => F.a p i) R.Ω := by
  have h : ContDiffOn ℝ ∞ (Real.log ∘ R.n) R.O :=
    R.smoothn.smoothOn.log fun p hp => (R.lapse p hp).ne'
  exact ((h.continuousOn_fderivWithin R.unique (by simp)).clm_apply
    (F.smooth i.succ).smoothOn.continuousOn).mono fun _ hp => hp.1

end Frame
end Curvature.ScalarRegion
