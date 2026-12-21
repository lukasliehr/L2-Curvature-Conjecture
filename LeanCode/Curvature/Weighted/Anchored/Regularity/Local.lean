import Curvature.Weighted.Anchored.Basic
import Curvature.Weighted.EllipticNorms.Arrays
import Curvature.Elliptic.DifferenceQuotient.LocalHessian

/-!
# Local integer orders of the differentiated flux

For `st:fd204-1:anchored-correction`, multiplication by a smooth
matrix preserves each local Sobolev order. No global bound on a
derivative of the coefficient is needed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Anchored.Regularity

open Sobolev Mixed
open Elliptic (Mat)
open Elliptic.DifferenceQuotient (coord matrixAction applyField WeakDivergence local_hessian)
variable {m : ℕ} {U F : X → X} {q : X → Mat}

abbrev d {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin 3) (f : X → V) := derivative ⊤ (unitIndex i) f

def flux (q : X → Mat) (U F : X → X) (x : X) := euclideanOperator (q x) (U x) + F x

def correction (q : X → Mat) (U F : X → X) (j : Fin 3) : X → X :=
  flux (coord j q) U (d j F)

def entry (i j : Fin 3) : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun := fun A => A i j
  map_add' := by intros; rfl
  map_smul' := by intros; rfl }

theorem matrix_apply (q : X → Mat) (U : X → X) (i : Fin 3) (x : X) :
    euclideanOperator (q x) (U x) i = ∑ j : Fin 3, q x i j * U x j := rfl

theorem entry_smooth (hq : ContDiff ℝ ∞ q) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x => q x i j) :=
  (entry i j).contDiff.comp hq

theorem entry_deriv (hq : ContDiff ℝ ∞ q) (i j k : Fin 3) (x : X) :
    fderiv ℝ (fun y => q y i j) x (axis k) = coord k q x i j :=
  DFunLike.congr_fun ((entry i j).hasFDerivAt.comp x
    (hq.differentiable (by simp) x).hasFDerivAt).fderiv (axis k)

theorem local_entries : LocalSobolev ⊤ m U ↔
    ∀ i : Fin 3, LocalSobolev ⊤ m (fun x => U x i) := by
  have he (v : X) (i : Fin 3) : coordinate (EuclideanSpace.basisFun (Fin 3) ℝ) i v = v i := by
    simp [coordinate_apply]
  simpa only [he] using (localSobolev_iff_coordinates
    (EuclideanSpace.basisFun (Fin 3) ℝ) (s := m) (Ω := ⊤) (f := U))

theorem local_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : X → V} (hu : LocalSobolev ⊤ m u) (hv : LocalSobolev ⊤ m v) :
    LocalSobolev ⊤ m (fun x => u x + v x) := by
  refine ⟨fun K hk hc => (hu.localL2 K hk hc).add (hv.localL2 K hk hc),fun a => ?_⟩
  obtain ⟨f,hf,hd⟩ := hu.exists_deriv a
  obtain ⟨g,hg,he⟩ := hv.exists_deriv a
  exact ⟨_,fun K hk hc => (hf K hk hc).add (hg K hk hc),hd.add he⟩

theorem local_apply (hq : ContDiff ℝ ∞ q) (hu : LocalSobolev ⊤ m U) :
    LocalSobolev ⊤ m (applyField q U) := by
  apply local_entries.mpr
  intro i
  have h (j : Fin 3) : LocalSobolev ⊤ m (fun x => q x i j * U x j) :=
    (local_entries.mp hu j).mul_smooth (entry_smooth hq i j).contDiffOn
  simp only [applyField,matrix_apply,Fin.sum_univ_three]
  exact local_add (local_add (h 0) (h 1)) (h 2)

theorem local_correction (hq : ContDiff ℝ ∞ q) (hu : LocalSobolev ⊤ m U)
    (hf : LocalSobolev ⊤ (m+1) F) (j : Fin 3) :
    LocalSobolev ⊤ m (correction q U F j) :=
  local_add (local_apply (Elliptic.DifferenceQuotient.coord_smooth hq j) hu)
    (hf.first_derivative j)

theorem promote {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} (h : LocalSobolev ⊤ 1 f) (hd : ∀ i, LocalSobolev ⊤ m (d i f)) :
    LocalSobolev ⊤ (m+1) f := by
  refine ⟨h.localL2,?_⟩
  rintro ⟨α,hα⟩
  change ∃ v, LocalL2 ⊤ v ∧ HasWeakPartial ⊤ α f v
  have ha := mem_indices.mp hα
  induction α using Mixed.index_induction with
  | base =>
    refine ⟨_,h.localL2,?_⟩
    rw [HasWeakPartial,coordinateDirections_zero]
    exact HasWeakDeriv.refl h.localL2.locallyIntegrable
  | step α i _ =>
    rw [degree_step] at ha
    obtain ⟨v,hv,he⟩ := (hd i).exists_deriv ⟨α,mem_indices.mpr (by omega)⟩
    exact ⟨v,hv,((h.first_weak i).append he).perm
      (List.perm_append_comm.trans (coordinateDirections_step α i).symm)⟩

end Curvature.Weighted.Anchored.Regularity
