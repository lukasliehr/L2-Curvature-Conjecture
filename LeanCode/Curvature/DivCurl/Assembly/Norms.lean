import Curvature.DivCurl.Components.Fields
import Curvature.Tensor.Derivative.Regular

/-!
# Scalar lengths on a maximal vacuum hypersurface

Corollary 135.9, `lem:divcurl:spacetime`. The chosen observer computes
the length of the ambient tensor in all its slots. No ambient basis
enters the final value.
-/

open Filter Module Set
open scoped Bundle ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}

local notation "I" => 𝓘(ℝ, E)

def kTensor : Tensor.Field E M 0 2 := Tensor.ofFormField h.k

def dkTensor : Tensor.Field E M 0 3 :=
  Tensor.covariantDerivative (finBasis ℝ E) h.spatial.toSmoothMetric h.kTensor

/-- Ricci as a continuous bilinear map in each tangent space, from the
smooth local metric representative used to define `ricciValue`. -/
def ricciForm (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  letI : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := h.spatial.tangentMetric
  (Chart.ricci (h.spatial.representative p) (extChartAt I p p)).bilinearComp
    (chartD I p p) (chartD I p p)

theorem ricciForm_apply (u v : TangentSpace I p) :
    h.ricciForm p u v = h.spatial.ricciValue p u v := rfl

def ricciTensor : Tensor.Field E M 0 2 := Tensor.ofFormField h.ricciForm

def kLength (p : M) := h.spatial.tensorNorm (h.kTensor p)

def dkLength (p : M) := h.spatial.tensorNorm (h.dkTensor p)

def ricciLength (p : M) := h.spatial.tensorNorm (h.ricciTensor p)

def ambientLength (p : M) :=
  Real.sqrt (h.ambient.observerSq 0 (T p)
    (h.adapted (Classical.choice (frame_nonempty h.spatial h.spatial_dim p))))

theorem ambientLength_frame (b : Frame h.spatial p) :
    h.ambientLength p = spacetimeNorm (h.ambientArray b) := by
  rw [ambientLength, h.ambient_norm b, Real.sqrt_sq (spacetimeNorm_nonneg _)]

theorem ambientLength_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : Basis κ ℝ (TangentSpace J (j p))) :
    h.ambientLength p = Real.sqrt (h.ambient.observerSq 0 (T p) c) := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim p
  rw [h.ambientLength_frame b, h.ambient_norm b c, Real.sqrt_sq (spacetimeNorm_nonneg _)]

theorem kLength_frame (b : Frame h.spatial p) :
    h.kLength p = blockNorm (h.kBlock b) := h.kBlock_norm b

theorem dkLength_frame (b : Frame h.spatial p) :
    h.dkLength p = threeNorm (h.dkArray b) := h.dkArray_norm b

theorem ricciLength_frame (b : Frame h.spatial p) :
    h.ricciLength p = blockNorm (ricci h.spatial b) := by
  have he : tensorBlock b.val (h.ricciTensor p) = ricci h.spatial b := by
    letI := tangent_finite I p
    ext i l
    rw [ricciTensor, Tensor.ofFormField, tensorBlock_ofBilinear]
    rfl
  rw [← he]
  exact tensorNorm_block (b := b.val) (L := h.spatial.flat p) (fun i j => b.property i j) _

theorem kLength_nonneg (p : M) : 0 ≤ h.kLength p := Real.sqrt_nonneg _
theorem dkLength_nonneg (p : M) : 0 ≤ h.dkLength p := Real.sqrt_nonneg _
theorem ricciLength_nonneg (p : M) : 0 ≤ h.ricciLength p := Real.sqrt_nonneg _
theorem ambientLength_nonneg (p : M) : 0 ≤ h.ambientLength p := Real.sqrt_nonneg _

end Curvature.DivCurl.MaximalVacuum
