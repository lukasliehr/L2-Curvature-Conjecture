import Curvature.Geometry.Current.OneForm
import Curvature.Atoms.FaceMeasure.Section
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Smooth traces on a face

For `st:strategyoftheproof:weakly-regular`, read a trace in any
orthonormal basis and prove smoothness in an arbitrary local frame.
The metric matrix in that frame is invertible up to the boundary.
-/

open Filter MeasureTheory Bundle FiberBundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Curvature.Atoms.FaceTrace

open Observer

section Algebra

variable {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : LinearMap.BilinForm ℝ V} {v : ι → V}

theorem ortho_basis [FiniteDimensional ℝ V] (hd : finrank ℝ V = Fintype.card ι)
    (h : ∀ i j, k (v i) (v j) = if i = j then 1 else 0) :
    ∃ b : Basis ι ℝ V, (∀ i, b i = v i) ∧ OrthoFrame k b := by
  have hi : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    have he := congrArg (k (v i)) ha
    simpa [map_sum,map_smul,h] using he
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hi hd.symm,?_,?_⟩
  · intro i
    simp
  · intro i j
    simpa using h i j

theorem matrix_formula {b : Basis ι ℝ V} (hb : OrthoFrame k b) (c : Basis κ ℝ V)
    (L : LinearMap.BilinForm ℝ V) :
    (∑ i, L (b i) (b i)) =
      ∑ i, ∑ j, (LinearMap.BilinForm.toMatrix c k)⁻¹ i j * L (c i) (c j) := by
  rw [hb.inverse_gram c]
  simp only [Matrix.of_apply,Finset.sum_mul]
  have hL (u : V) : L u u = ∑ i, ∑ j, c.repr u i * c.repr u j * L (c i) (c j) := by
    calc
      _ = L.flip u (∑ i, c.repr u i • c i) := by rw [c.sum_repr]; rfl
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul,smul_eq_mul]
        change c.repr u i * L (c i) u = _
        conv_lhs => arg 2; rw [← c.sum_repr u]
        simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]
  simp_rw [hL (b _)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Algebra

section Matrix

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [Fintype ι] [DecidableEq ι] {U : Set M} {A : M → Matrix ι ι ℝ}

private theorem smooth_det (ha : ∀ i j, ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun x => A x i j) U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun x => (A x).det) U := by
  simp only [Matrix.det_apply']
  apply contMDiffOn_finsetSum
  intro σ _
  apply contMDiffOn_const.mul
  apply contMDiffOn_finsetProd
  intro i _
  exact ha _ _

theorem smooth_inverse (ha : ∀ i j, ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun x => A x i j) U)
    (hi : ∀ x ∈ U, (A x).det ≠ 0) (i j : ι) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun x => (A x)⁻¹ i j) U := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  refine ((smooth_det ha).inv₀ hi).mul (smooth_det (A := fun x =>
    (A x).updateRow j (Pi.single i 1)) ?_)
  intro p q
  by_cases hp : p = j
  · simp only [Matrix.updateRow_apply,hp,if_true]
    exact contMDiffOn_const
  · simp only [Matrix.updateRow_apply,if_neg hp]
    exact ha _ _

end Matrix

end Curvature.Atoms.FaceTrace
