import Curvature.Registration.Family.Energy.LocalScalar
import Curvature.Registration.Family.Energy.FrameTrace
import Curvature.Registration.Family.Geometry.Coordinates

/-!
# Scalar differential and metric Hessian trace in normal coordinates

For `st:fm195-2:strip-energy`, the ambient scalar is only assumed smooth
near the chosen point. The correction for a differentiated frame direction
uses the full connection, including the time slot.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Energy

open Temporal (Model)
open ScalarRegion (CutData Frame Germ)
local notation "A" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,Model)

variable (R : UnitSlab true) {S : CutData} (F : Frame S) {p : Model}
    {f : R.M → ℝ}

theorem derivative_pullback (hs : S.O ⊆ SpatialCap.slab) (hp : p ∈ S.O)
    (hf : MDifferentiableAt A 𝓘(ℝ,ℝ) f (R.Y p)) (v : Model) :
    fderivWithin ℝ (f ∘ R.Y) S.O p v =
      mvfderiv A f (R.Y p) (R.frame p.1 p.2 v) := by
  have hd : MDifferentiableWithinAt D₄ A R.Y S.O p :=
    ((R.Y_smooth p (hs hp)).mdifferentiableWithinAt (by simp)).mono hs
  have h := mfderiv_comp_mfderivWithin p hf hd (S.unique p hp).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at h
  rw [h,R.frame_eq_on S.unique hs hp]
  rfl

theorem source_pullback (hs : S.O ⊆ SpatialCap.slab) (hp : p ∈ S.O)
    (hf : Germ S.O p (f ∘ R.Y))
    (h : ∀ᶠ q in 𝓝 (R.Y p), ∃ u U, ScalarRepresentative A f q q u U)
    (he : ∀ q ∈ S.O, ∀ i, R.frame q.1 q.2 (F.e q i) = R.C.e i (R.Y q))
    (hD : ∀ i, R.frame p.1 p.2 (S.covariant (fun q => F.e q i) p (F.e p i)) =
      R.C.metric.vectorDerivative (R.C.e i) (R.Y p) (R.C.e i (R.Y p))) :
    F.source (f ∘ R.Y) p = R.C.box f (R.Y p) := by
  obtain ⟨_,_,ht⟩ := h.self_of_nhds
  have hc : ContinuousWithinAt R.Y S.O p :=
    (R.Y_smooth.continuousOn.mono hs) p hp
  rw [source_frame F hp hf,Connection.Setting.box]
  refine Finset.sum_congr rfl fun i _ => congrArg (Connection.sign i * ·) ?_
  have hd := directional_derivative (Y := R.C.e i) R.C.metric.toSmoothMetric ht (R.C.smooth i)
  have heq : (fun q => fderivWithin ℝ (f ∘ R.Y) S.O q (F.e q i)) =ᶠ[𝓝[S.O] p]
      (Connection.D A (R.C.e i) f) ∘ R.Y := by
    filter_upwards [self_mem_nhdsWithin,hc.eventually h] with q hq hq'
    obtain ⟨_,_,hr⟩ := hq'
    dsimp only [Function.comp_apply,Connection.D]
    rw [derivative_pullback R hs hq (differentiable hr),he q hq]
  rw [heq.fderivWithin_eq (heq.eq_of_nhdsWithin hp),derivative_pullback R hs hp hd.1,
    derivative_pullback R hs hp (differentiable ht),he p hp,hD]
  exact (hd.2 _).symm

end Curvature.Registration.Family.Energy
