import Curvature.Strategy.Framed.Maximal.Restriction
import Curvature.Strichartz.FixedFace.Labels

/-!
# Normal labels of a uniform normal product

For the callers of `st:a20-fixed-bands:estimates`. By `st:fd149-2:slab` a uniform normal product on
`[0,S] × ℝ³` is a framed maximal slab over all its times. Its points are pairs `(t,x)`, and these
are normal labels for the framed product with the same adapted frame.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space)
open Optical.Lapse (UniformProduct)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open ProductSlab (Framed)
open TimeCut (Cut restricted)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] Optical.ReferenceCut.leafCharts Optical.ReferenceCut.leafManifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S Λ : ℝ}

/-- The frame of the full window is the frame of the product. -/
theorem full_frame (P : Framed S) (q : P.J × Space) (μ : Fin 4) :
    (P.setting P.full).e μ q = P.frame.e μ q := by
  have h := P.setting_frame P.full q μ
  have hi : P.into P.full = (id : P.J × Space → P.J × Space) := rfl
  rw [hi] at h
  exact (DFunLike.congr_fun (mfderiv_id (I := A) (x := q)).symm _).trans h

/-- The points of the full cut of a product are the points `(t,x)` of the product. -/
def cutLabels (D : UniformProduct S Λ) (P : Framed S) :
    Cut (cutClock D.times) (Time.Domain.closedInterval D.length) ≃ₜ P.full.J × Space :=
  (Homeomorph.setCongr (eq_univ_of_forall fun q => q.1.property)).trans (Homeomorph.Set.univ _)

theorem cutLabels_apply (D : UniformProduct S Λ) (P : Framed S)
    (p : Cut (cutClock D.times) (Time.Domain.closedInterval D.length)) :
    cutLabels D P p = p.val := rfl

/-- The framed maximal slab of `st:fd149-2:slab` over all times has the normal labels `(t,x)` of
every framed product with the same frame. -/
theorem cut_normalLabels (D : UniformProduct S Λ) (P : Framed S)
    (hP : ∀ (q : D.times × Space) (μ : Fin 4), P.frame.e μ q = D.fieldFrame q μ) :
    let K := Time.Domain.closedInterval D.length
    let C := D.cutting D.length Subset.rfl
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) Subset.rfl
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) Subset.rfl
    NormalLabels (D.framed_slab D.length Subset.rfl) P (cutLabels D P) := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) Subset.rfl
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) Subset.rfl
  exact ⟨C.etale D.space.slab.dimension,fun _ => rfl,fun p μ =>
    (D.cutFrame_map D.length Subset.rfl p μ).trans
      ((hP p.val μ).symm.trans (full_frame P p.val μ).symm)⟩

end Curvature.Strichartz.FixedFace
