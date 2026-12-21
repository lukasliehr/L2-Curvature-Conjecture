import Curvature.Einstein.State.Slab.Mixed
import Curvature.Wave.Centered.AllOrders.Forcing

/-!
# Bounded jets on the two-sided slab and its time changes

For `st:fd029-3:linear-step`, restrict the bounded spatial jet
families along the affine time changes before differentiating them.
This gives the mixed bounds on the translated and reversed closed slabs,
including all initial and final time faces.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration.BoundedJets
open Wave (Point centeredSlab BoundedMixed)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T L : ℝ} {f : Field V} (h : BoundedJets (Icc (-T) T) ⊤ f)

include h

theorem shift (_hT : 0 < T) (hL : 0 < L) (hLT : L ≤ 2*T) :
    ContDiffOn ℝ ∞ (fun z : Point 3 => f (z.1-T) z.2) (Wave.slab L) ∧
      BoundedMixed L (fun z : Point 3 => f (z.1-T) z.2) := by
  have he : MapsTo (fun t => t-T) (Icc 0 L) (Icc (-T) T) :=
    fun t ht => Wave.Centered.shift_time (Icc_subset_Icc_right hLT ht)
  have hc := h.reparam (contDiffOn_id.sub contDiffOn_const) he
  exact ⟨hc.joint_positive hL,hc.bounded_mixed hL⟩

theorem backward (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun z : Point 3 => f (-z.1) z.2) (Wave.slab T) ∧
      BoundedMixed T (fun z : Point 3 => f (-z.1) z.2) := by
  have he : MapsTo Neg.neg (Icc 0 T) (Icc (-T) T) := fun _ ht => Wave.Centered.negative_time ht
  have hc := h.reparam contDiffOn_id.neg he
  exact ⟨hc.joint_positive hT,hc.bounded_mixed hT⟩

theorem backward_neg (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun z : Point 3 => -f (-z.1) z.2) (Wave.slab T) ∧
      BoundedMixed T (fun z : Point 3 => -f (-z.1) z.2) :=
  h.neg.backward hT

theorem joint (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun z : Point 3 => f z.1 z.2) (centeredSlab T) := by
  have hs := (h.shift hT (by positivity : 0 < 2*T) le_rfl).1
  have he : MapsTo (fun z : Point 3 => (z.1+T,z.2)) (centeredSlab T) (Wave.slab (2*T)) :=
    fun _ hz => Wave.Centered.translate_time hz.1
  apply (hs.comp ((contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd) he).congr
  intro z _
  simp only [Function.comp_apply,add_sub_cancel_right]

end Curvature.Einstein.Iteration.BoundedJets
