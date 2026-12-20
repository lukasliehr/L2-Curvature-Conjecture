import Curvature.Extension.Classical.Boundary.Assembly.Fields
import Curvature.Extension.Classical.Boundary.Weak.Source
import Curvature.Extension.Classical.Low.Projection

/-!
# One smooth representative at every order

The orbit identities are used only near the origin in parameter space.
The resulting derivatives are identified on the whole spatial space.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open Curvature.Hilbert.ImplicitBall (pair)
open scoped ContDiff ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Residual Low Weighted
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 160000

variable {c : Choices} {K : ℝ} {M : ℕ → ℝ} {s : Param → Correction} {d : Data}

theorem sourceField_rep {y : Input} {v : X → CorrectionValue}
    (hv : ContDiff ℝ ∞ v) (hr : Interior.Represents y.fst v) (hz : Phi y = 0) :
    RepresentsY (F y) (sourceField v) := by
  have he := L0Raw_agrees (Ω := ⊤) (z := y.fst)
    (on_top (matrixField_congr hr.1)) (on_top (matrixField_congr hr.2))
    (Interior.matrix_smooth (Interior.first_smooth hv)).contDiffOn
    (Interior.matrix_smooth (Interior.second_smooth hv)).contDiffOn
  rw [F, hz, sub_zero]
  exact (L0_repr _).congr (on_volume he)

private theorem upper_of_pair (a : A Sym) (b : T Sym) {u k : X → Sym}
    (hj : SmoothPair (WithLp.toLp 2 (a,b)) u k) : a.representative = u :=
  a.representative_unique hj.upper.continuous hj.upper_ae

private theorem metric_of_pair {y : Input} {u k : X → Sym} (hj : SmoothPair (J y) u k) :
    u = fun x => metricField y.fst y.snd x - eSym := by
  have he := upper_of_pair (h y) (Residual.k y) hj
  funext x
  rw [metricField_eq, add_sub_cancel_left, he]

private theorem selected_metric_eq {u k : X → Sym}
    (hj : SmoothPair (J (selectedInput c d s)) u k) :
    u = fun x => selectedMetric c d s x - eSym :=
  (metric_of_pair hj).trans (congrArg (fun v : X → Sym => fun x => v x - eSym)
    (show metricField (selectedInput c d s).fst (selectedInput c d s).snd =
      selectedMetric c d s by rfl))

private theorem metric_regular {u : X → Sym}
    (he : u = fun x => selectedMetric c d s x - eSym) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (selectedMetric c d s) := by
  have hh : selectedMetric c d s = fun x => u x + eSym := by
    funext x
    rw [he, sub_add_cancel]
  rw [hh]
  exact hu.add contDiff_const

theorem fields (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) :
    Nonempty (Fields c d s) := by
  obtain ⟨hc,hj⟩ := orbit_smooth h b hp
  obtain ⟨hc',hj'⟩ := orbit_eventually h b hp
  obtain ⟨V,U,hv,hv'⟩ := translation_correction (z := selectedCorrection c d s)
    (G := correctionPath c d s) hc hc'
  obtain ⟨u,k,hk,hk'⟩ := translation_pair (u := J (selectedInput c d s))
    (F := joinedPath c d s) hj hj'
  have hy : selectedInput c d s ∈ Metric.ball 0 τ := ball_mem h b hp
  have hg := selected_metric_eq hk
  have hgs := metric_regular hg hk.upper
  rw [hg] at hk hk'
  let v := correctionField V U
  have hs : ContDiff ℝ ∞ v := correctionField_smooth hv.upper hv.lower
  have he : Interior.second v = U := correctionField_second hv.upper hv.lower hv.lower_ae
  have hr : Interior.Represents (selectedCorrection c d s) v :=
    ⟨hv.upper_ae.symm, hv.lower_ae.symm.trans (.of_forall fun x => congrFun he.symm x)⟩
  have hf : ContDiff ℝ ∞ (sourceField v) :=
    localLinear_smooth (Interior.first_smooth hs) (Interior.second_smooth hs)
  have hy' : Phi (selectedInput c d s) = 0 := vanishing_constraints h b hp
  refine ⟨⟨v, k, hs, hgs, hk.lower, hf, hr, hk, sourceField_rep hs hr hy', ?_, hk', hy,
    (exterior_selection h b hp).1, vanishing_raw h b hp, (on_closed_ball h b hp).2.1⟩⟩
  intro m α
  rw [he]
  exact hv' m α

end Curvature.Extension.Classical.Boundary
