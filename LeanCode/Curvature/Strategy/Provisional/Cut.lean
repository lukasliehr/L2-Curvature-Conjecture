import Curvature.Optical.Lapse.Bounds.Mixed
import Curvature.Strategy.Framed.Estimates.Charts

/-!
# Shorter prefixes of a framed product

For the last assertion of `st:fm152-1:provisional-data`. The same lapse, metric and frame define a
framed product on `[0,r]`, `0 < r ≤ S`. By unique derivatives on the slabs all derived fields are
the restrictions, so that every mixed norm on `[0,r]` is at most the one on `[0,S]`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Strategy.Provisional

open Bel (ChartPoint ChartSpace ChartSmooth)
open Optical.Lapse (Framed slab)

variable {S r : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
    {z : ChartPoint}

theorem slab_subset (h : r ≤ S) : slab r ⊆ slab S := fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans h⟩,hz.2⟩

theorem smooth_subset (h : r ≤ S) {f : ChartPoint → F} (hf : ChartSmooth (slab S) f) :
    ChartSmooth (slab r) f := fun z hz => by
  obtain ⟨g,D,ho,hzD,hg,he⟩ := hf z (slab_subset h hz)
  exact ⟨g,D,ho,hzD,hg,he.mono (inter_subset_inter_left _ (slab_subset h))⟩

/-- The framed product on the prefix `[0,r]`. -/
def cut (B : Framed S) (hr : r ∈ Ioc 0 S) : Framed r where
  n := B.n
  g := B.g
  frame := B.frame
  length := hr.1
  n_pos hz := B.n_pos (slab_subset hr.2 hz)
  smooth_n := smooth_subset hr.2 B.smooth_n
  smooth_g := smooth_subset hr.2 B.smooth_g
  symmetric z hz := B.symmetric z (slab_subset hr.2 hz)
  positive hz := B.positive (slab_subset hr.2 hz)
  ortho z hz := B.ortho z (slab_subset hr.2 hz)
  adapted z hz := B.adapted z (slab_subset hr.2 hz)
  smooth_e i := smooth_subset hr.2 (B.smooth_e i)

variable (B : Framed S) (hr : r ∈ Ioc 0 S)

include B hr in
theorem within_cut {f : ChartPoint → F} (hf : ContDiffOn ℝ ∞ f (slab S)) (hz : z ∈ slab r) :
    fderivWithin ℝ f (slab r) z = fderivWithin ℝ f (slab S) z :=
  ((hf.differentiableOn (by simp) z (slab_subset hr.2 hz)).hasFDerivWithinAt.mono
    (slab_subset hr.2)).fderivWithin ((cut B hr).unique z hz)

include B hr in
theorem within_eqOn {f h : ChartPoint → F} (hf : ContDiffOn ℝ ∞ f (slab S))
    (he : EqOn h f (slab r)) (hz : z ∈ slab r) :
    fderivWithin ℝ h (slab r) z = fderivWithin ℝ f (slab S) z :=
  (fderivWithin_congr he (he hz)).trans (within_cut B hr hf hz)

theorem cut_Γ (hz : z ∈ slab r) : (cut B hr).Γ z = B.Γ z :=
  congrArg (fun D => (ContinuousLinearMap.compL ℝ ChartPoint (Chart.Lin ChartPoint ℝ) ChartPoint
    (B.metric z).inverse).comp (Chart.koszul D)) (within_cut B hr B.metric_smooth hz)

theorem cut_curvature (hz : z ∈ slab r) : (cut B hr).curvature z = B.curvature z := by
  have h := within_eqOn B hr B.Γ_smooth (fun z hz => cut_Γ B hr hz) hz
  rw [Optical.Lapse.Fields.curvature,Optical.Lapse.Fields.curvature,h,cut_Γ B hr hz]

theorem cut_four (hz : z ∈ slab r) (X Y Z W : ChartPoint) :
    (cut B hr).four z X Y Z W = B.four z X Y Z W := by
  change B.metric z ((cut B hr).curvature z X Y W) Z = B.metric z (B.curvature z X Y W) Z
  rw [cut_curvature B hr hz]

theorem cut_derivative {Y : ChartPoint → ChartPoint} (hY : ContDiffOn ℝ ∞ Y (slab S))
    (hz : z ∈ slab r) : (cut B hr).derivative Y z = B.derivative Y z :=
  congrArg₂ (fun a b => a + b.flip (Y z)) (within_cut B hr hY hz) (cut_Γ B hr hz)

theorem cut_k (hz : z ∈ slab r) (X Y : ChartSpace) : (cut B hr).k z X Y = B.k z X Y := by
  change -B.metric z ((cut B hr).derivative B.T z (0,X)) (0,Y) =
    -B.metric z (B.derivative B.T z (0,X)) (0,Y)
  rw [cut_derivative B hr B.T_smooth hz]

theorem cut_Aform (hz : z ∈ slab r) (X : ChartPoint) : (cut B hr).Aform z X = B.Aform z X := by
  ext i j
  change (B.frame z).repr ((cut B hr).derivative (B.e j) z X) i =
    (B.frame z).repr (B.derivative (B.e j) z X) i
  rw [cut_derivative B hr (B.e_smooth j) hz]

theorem cut_conn (hz : z ∈ slab r) (μ α β : Fin 4) :
    (cut B hr).conn μ α β z = B.conn μ α β z := by
  change Connection.lower ((cut B hr).Aform z (B.e μ z)) α β =
    Connection.lower (B.Aform z (B.e μ z)) α β
  rw [cut_Aform B hr hz]

theorem cut_R (hz : z ∈ slab r) (i : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    (cut B hr).R i z = B.R i z := cut_four B hr hz _ _ _ _

section Arrays

variable {U V : ι → ChartPoint → ℝ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S))
    (h : ∀ i, EqOn (V i) (U i) (slab r))
include hU h

theorem cut_full (i : Fin 4 × ι) : EqOn ((cut B hr).full V i) (B.full U i) (slab r) :=
  fun z hz => congrArg (fun D => D (B.e i.1 z)) (within_eqOn B hr (hU i.2) (h i.2) hz)

theorem cut_d (i : Fin 3 × ι) : EqOn ((cut B hr).d V i) (B.d U i) (slab r) :=
  fun z hz => congrArg (fun D => D (B.e i.1.succ z)) (within_eqOn B hr (hU i.2) (h i.2) hz)

theorem cut_dt (i : ι) : EqOn ((cut B hr).dt V i) (B.dt U i) (slab r) :=
  fun z hz => congrArg (fun D => D (B.T z)) (within_eqOn B hr (hU i) (h i) hz)

end Arrays

/-- Mixed norms decrease on shorter prefixes. -/
theorem cut_mixed [Fintype ι] {U V : ι → ChartPoint → ℝ} (h : ∀ i, EqOn (V i) (U i) (slab r))
    (q p : ℝ≥0∞) : (cut B hr).mixed q p V ≤ B.mixed q p U := by
  refine le_trans (eLpNorm_congr_ae ?_).le (eLpNorm_mono_measure _
    (Measure.restrict_mono (Icc_subset_Icc_right hr.2) le_rfl))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine congrArg (fun f => eLpNorm f p (B.leaf t)) (funext fun x => ?_)
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (h i (show (t,x) ∈ slab r from ⟨ht,mem_univ _⟩)))

theorem cut_vacuum (hv : B.Vacuum) : (cut B hr).Vacuum := fun z hz X Y =>
  (Finset.sum_congr rfl fun i _ => congrArg (Connection.sign i * ·)
    (cut_four B hr hz _ _ _ _)).trans (hv z (slab_subset hr.2 hz) X Y)

theorem cut_maximal (hm : B.Maximal) : (cut B hr).Maximal := fun z hz =>
  (Finset.sum_congr rfl fun _ _ => cut_k B hr hz _ _).trans (hm z (slab_subset hr.2 hz))

theorem cut_coulomb (hc : B.Coulomb) : (cut B hr).Coulomb := fun z hz j l => by
  refine Eq.trans ?_ (hc z (slab_subset hr.2 hz) j l)
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_)
  · exact congrArg (fun D => D (B.e i.succ z))
      (within_eqOn B hr (B.conn_smooth _ _ _) (fun z hz => cut_conn B hr hz _ _ _) hz)
  · rw [cut_conn B hr hz,cut_conn B hr hz]

end Curvature.Strategy.Provisional
