import Curvature.Bel.OtherTraces.Leaf
import Curvature.Bel.GraphInput.Spatial

/-!
# The upper and optional lower time traces

Lemma 19.44 (`st:fd021-1:other-traces`). Both actions have the
unit coordinate time Jacobian. The sign reversal at the lower
face is handled before taking the positive part. Coincident time
cuts need no transversality.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.OpenData

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P)

private theorem time_measure {i : c.Index} {t : ℝ} (ht : A.data.face i ⊆ R.leaf t)
    (hd : ∀ p ∈ A.data.face i, |fderiv ℝ (A.data.f i) p (1,0)| = 1) :
    (A.data.σ i).restrict (A.data.face i) =
      (MeasureTheory.volume.restrict (Prod.snd '' A.data.face i)).map (fun x => (t,x)) := by
  have hk := A.data.compact_face i
  have hj := (R.projection_leaf t ht).2.2
  rw [← A.data.spatial i hk inter_subset_right hd hj, Measure.map_map
    measurable_prodMk_left measurable_snd]
  symm
  refine Eq.trans (Measure.map_congr ?_) Measure.map_id
  filter_upwards [ae_restrict_mem hk.measurableSet] with p hp
  exact Prod.ext (ht hp).2.symm rfl

private theorem time_trace {i : c.Index} {t : ℝ}
    (ht : A.data.face i = c.D ∩ R.leaf t)
    (hd : ∀ p ∈ A.data.face i, |fderiv ℝ (A.data.f i) p (1,0)| = 1)
    (f : ChartPoint → ℝ)
    (he : ∀ p ∈ A.data.face i, f p = R.density p * (P p (R.T p) / R.n p)) :
    (∫ p in A.data.face i, f p ∂A.data.σ i) =
      ∫ p in c.D ∩ R.leaf t, P p (R.T p) ∂R.leafMeasure t := by
  have hk := A.data.compact_face i
  have hs : A.data.face i ⊆ R.leaf t := ht.le.trans inter_subset_right
  rw [← ht, R.leaf_integral t hk hs, A.time_measure hs hd,
    (measurableEmbedding_prodMk_left t).integral_map]
  apply setIntegral_congr_fun (hk.image continuous_snd).measurableSet
  intro x hx
  have hp : (t,x) ∈ A.data.face i := (R.projection_leaf t hs).1.ge hx
  have hn := (R.lapse _ (A.face_O hp)).1
  dsimp only
  rw [he _ hp, R.leaf_factor (A.face_O hp)]
  field_simp

theorem top_trace :
    (∫ p in A.data.face c.top, -A.data.action c.top A.V p ∂A.data.σ c.top) =
      ∫ p in c.D ∩ R.leaf c.ell, P p (R.T p) ∂R.leafMeasure c.ell := by
  refine A.time_trace A.face_top (fun _ hp => ?_) _ fun _ hp => ?_
  · rw [A.derivative_top hp]
    norm_num
  · rw [A.action_top hp, neg_neg]

theorem bottom_trace (hn : ∀ p ∈ R.O, ∀ X, R.futureCausal p X → 0 ≤ P p X) (s : c.Low) :
    (∫ p in A.data.face (c.bottom s), max (A.data.action (c.bottom s) A.V p) 0
      ∂A.data.σ (c.bottom s)) =
      ∫ p in c.D ∩ R.leaf s.val, P p (R.T p) ∂R.leafMeasure s.val := by
  refine A.time_trace (A.face_bottom s) (fun _ hp => ?_) _ fun p hp => ?_
  · rw [A.derivative_bottom s hp]
    norm_num
  · have ho := A.face_O hp
    rw [A.action_bottom s hp, max_eq_left]
    exact mul_nonneg (R.density_pos ho).le
      (div_nonneg (hn p ho _ (R.future_normal ho)) (R.lapse p ho).1.le)

end Curvature.Bel.OpenData
