import Curvature.Cartan.Slab.Basic
import Curvature.Cartan.Conventions
import Curvature.Bel.Vacuum

/-!
# Weyl curvature in the reference frame

Definition 122.7 (`st:cartan-wave:slab`), item (3) and proof step 4.
The lowered curvature entries, the full covariant jet and the algebraic
Weyl tensor are identified on the original manifold including both caps.
-/

open Filter Module Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Cartan
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

namespace ReferenceSlab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} (h : ReferenceSlab C J a b Φ)

/-- The frame fixes all four indices, independently of time. -/
def curvature (C : Setting I g t) (p : M) : Components :=
  fun i j k l => Connection.lower (C.F i j p) k l

theorem curvature_entry (C : Setting I g t) (p : M) (i j k l : Slot) :
    curvature C p i j k l = C.metric.four p (C.e i p) (C.e j p) (C.e k p) (C.e l p) :=
  (C.four_eq_F i j k l p).symm

theorem curvature_tensor (C : Setting I g t) (p : M) :
    Bel.entries (C.frame p) (C.metric.jetTensor 0 p) = curvature C p := by
  funext i j k l
  exact (Cartan.curvature_entry _ _ _ _ _ _).trans (curvature_entry C p i j k l).symm

theorem curvature_smooth (C : Setting I g t) (i j k l : Slot) :
    SmoothScalar I (fun p => curvature C p i j k l) :=
  (SmoothScalar.constant (Connection.sign k)).mul (C.smooth_F i j k l)

theorem bracket (C : Setting I g t) (p : M) (i j : Slot) :
    VectorField.mlieBracket I (C.e i) (C.e j) p = ∑ k, C.structureCoeff i j k p • C.e k p :=
  (C.lieBracket _ _ _).symm.trans (C.bracket_frame i j p)

include h

theorem weyl_entries (p : M) : WeylArray.IsWeyl (curvature C p) := by
  have he : curvature C p = fun i j k l => C.metric.four p (C.frame p i)
      (C.frame p j) (C.frame p k) (C.frame p l) :=
    funext fun i => funext fun j => funext fun k => funext fun l => curvature_entry C p i j k l
  rw [he]
  exact Bel.vacuum_entries C.metric (C.orthonormal p) (h.vacuum p)

theorem weyl (p : M) : Weyl (C.metric.flat p) (C.metric.jet 0 p).toMultilinearMap := by
  letI := tangent_finite I p
  have ho : Observer.LorentzFrame (C.metric.flat p).toLinearMap (C.frame p) 0 :=
    C.orthonormal p
  have hw : Bel.IsWeyl (C.metric.flat p) (C.metric.jetTensor 0 p) := by
    apply Bel.isWeyl_of_entries ho
    rw [curvature_tensor]
    exact h.weyl_entries p
  simpa only [SmoothMetric.jetTensor, LinearEquiv.apply_symm_apply] using
    (weyl_real ho (C.metric.jetTensor 0 p)).mpr hw

end ReferenceSlab
end Curvature.Cartan
