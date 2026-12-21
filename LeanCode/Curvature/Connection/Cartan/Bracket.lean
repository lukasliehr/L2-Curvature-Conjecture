import Curvature.Connection.Connection
import Curvature.Connection.Entries

/-!
# Brackets of the adapted frame

Lemma 37.4 (`st:connection:bracket`). The torsion identity uses the
actual derivative in the full tangent space at a boundary point.
The temporal coefficient of a spatial bracket vanishes by symmetry
of the signed second form.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

theorem structure_eq (μ ν l : Fin 4) (p : M) :
    C.structureCoeff μ ν l p = C.A μ p l ν - C.A ν p l μ := by
  rw [structureCoeff,bracket,map_sub,Finsupp.sub_apply]
  rfl

theorem lie_frame (μ ν : Fin 4) (p : M) :
    VectorField.mlieBracket I (C.e μ) (C.e ν) p =
      ∑ l, C.structureCoeff μ ν l p • C.e l p :=
  (C.lieBracket _ _ _).symm.trans (C.bracket_frame _ _ _)

theorem temporal_structure (i : Fin 3) (p : M) :
    C.structureCoeff 0 i.succ 0 p = C.a i p ∧
      ∀ j : Fin 3, C.structureCoeff 0 i.succ j.succ p = C.R i j p := by
  constructor
  · rw [C.structure_eq,(C.temporal_boost i p).1,
      show C.A i.succ p 0 0 = 0 from (C.skew_entries p _).1,sub_zero]
  · intro j
    rw [C.structure_eq,(C.spatial_boost i j p).2.1,sub_neg_eq_add,add_comm]
    rfl

theorem temporal_bracket (i : Fin 3) (p : M) :
    VectorField.mlieBracket I (C.e 0) (C.e i.succ) p =
      C.a i p • C.e 0 p + ∑ j : Fin 3, C.R i j p • C.e j.succ p := by
  rw [C.lie_frame,Fin.sum_univ_succ,(C.temporal_structure i p).1]
  simp_rw [(C.temporal_structure i p).2]

theorem spatial_structure (i j : Fin 3) (p : M) :
    C.structureCoeff i.succ j.succ 0 p = 0 ∧
      ∀ l : Fin 3, C.structureCoeff i.succ j.succ l.succ p = C.r i p l j - C.r j p l i := by
  constructor
  · rw [C.structure_eq,(C.spatial_boost i j p).1,(C.spatial_boost j i p).1,C.k_symm,sub_self]
  · exact fun _ => C.structure_eq _ _ _ _

theorem spatial_bracket (i j : Fin 3) (p : M) :
    VectorField.mlieBracket I (C.e i.succ) (C.e j.succ) p =
      ∑ l : Fin 3, (C.r i p l j - C.r j p l i) • C.e l.succ p := by
  rw [C.lie_frame,Fin.sum_univ_succ,(C.spatial_structure i j p).1,zero_smul,zero_add]
  simp_rw [(C.spatial_structure i j p).2]

end Curvature.Connection.Setting
