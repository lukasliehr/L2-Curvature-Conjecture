import Curvature.Einstein.State.Slab.Uniform

/-!
# Joint smoothness of bounded spatial jets

For `st:fd029-3:linear-step`, a time derivative and every spatial
derivative again belong to a smooth family in the supremum norm. The
closed-slab differential criterion gives joint smoothness by induction.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex)
open Wave (Point)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} {w : MultiIndex 3 → ℝ → Domain →ᵇ V} {f : Field V}

namespace JetFamily

variable (h : JetFamily (Icc 0 T) w)

include h

theorem continuous (α : MultiIndex 3) :
    ContinuousOn (fun p : Point 3 => w α p.1 p.2) (Wave.slab T) := by
  have hc : ContinuousOn (fun p : Point 3 => w α p.1) (Wave.slab T) :=
    (h.smooth α).continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp)
  exact continuous_eval.comp_continuousOn (hc.prodMk continuous_snd.continuousOn)

theorem spatial_derivative (α : MultiIndex 3) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Domain) :
    HasFDerivAt (w α t)
      (∑ i, (EuclideanSpace.proj i : Domain →L[ℝ] ℝ).smulRight (w (α + Mixed.unitIndex i) t x)) x := by
  have hc := Optical.coordinate_partials (f := ⇑(w α t)) (A := fun i => ⇑(w (α+Mixed.unitIndex i) t))
    isOpen_univ (fun _ => (w _ _).continuous.continuousOn)
    (fun i y _ => by simpa only [zero_smul,add_zero] using! h.line t ht α i y 0)
  have he : fderiv ℝ (w α t) x =
      ∑ i, (EuclideanSpace.proj i : Domain →L[ℝ] ℝ).smulRight (w (α + Mixed.unitIndex i) t x) := by
    ext v
    rw [hc.2 _ (mem_univ x), sum_apply]
    rfl
  rw [← he]
  exact ((contDiffOn_univ.mp hc.1).differentiable one_ne_zero x).hasFDerivAt

theorem joint_finite (hT : 0 < T) (k : ℕ) (α : MultiIndex 3) :
    ContDiffOn ℝ k (fun p : Point 3 => w α p.1 p.2) (Wave.slab T) := by
  induction k generalizing w α with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using h.continuous α
  | succ k ih =>
    let A (p : Point 3) := derivWithin (w α) (Icc 0 T) p.1 p.2
    let B (p : Point 3) := ∑ i,
      (EuclideanSpace.proj i : Domain →L[ℝ] ℝ).smulRight (w (α + Mixed.unitIndex i) p.1 p.2)
    have hA : ContDiffOn ℝ k A (Wave.slab T) := ih (h.derivative (uniqueDiffOn_Icc hT)) α
    have hB : ContDiffOn ℝ k B (Wave.slab T) := by
      unfold B
      apply ContDiffOn.sum
      intro i _
      exact ((ContinuousLinearMap.smulRightL ℝ Domain V) (EuclideanSpace.proj i)).contDiff.comp_contDiffOn
        (ih h (α + Mixed.unitIndex i))
    apply Wave.slab_partials hT (h.continuous α) hA hB _
      (fun p hp => h.spatial_derivative α _ hp p.2)
    intro p hp
    exact (BoundedContinuousFunction.evalCLM ℝ p.2).hasFDerivAt.comp_hasDerivWithinAt p.1
      (((h.smooth α).differentiableOn (by simp)) _ hp).hasDerivWithinAt

theorem joint (hT : 0 < T) (α : MultiIndex 3) :
    ContDiffOn ℝ ∞ (fun p : Point 3 => w α p.1 p.2) (Wave.slab T) :=
  contDiffOn_infty.mpr (fun k => h.joint_finite hT k α)

end JetFamily

theorem BoundedJets.joint_positive (h : BoundedJets (Icc 0 T) ⊤ f) (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun p : Point 3 => f p.1 p.2) (Wave.slab T) := by
  obtain ⟨w,hw,he⟩ := h.family
  refine (hw.joint hT 0).congr fun p hp => ?_
  rw [he 0 p.1 hp,jets,Mixed.derivs_zero]

end Curvature.Einstein.Iteration
