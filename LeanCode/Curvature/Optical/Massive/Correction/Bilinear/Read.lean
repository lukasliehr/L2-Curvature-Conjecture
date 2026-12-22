import Curvature.Optical.CutTrace.Setting

/-!
# Reading the transported covectors and bilinear forms

The component lists for covariant tensors use words of length one
and two. The first is identified isometrically with the spatial
component plane. Both readings use the actual transported basis.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Bilinear

open Sharp (X)
open Sharp.Frame (ListSpace Word SlabField)
open CutTrace (Base)

abbrev One := ListSpace (0+1)
abbrev Two := ListSpace (0+2)

def read : One →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun q := WithLp.toLp 2 fun i => q ![i]
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem read_apply (q : One) (i : Fin 2) : read q i = q ![i] := rfl

theorem norm_read (q : One) : ‖read q‖ = ‖q‖ := by
  let e : Fin 2 ≃ Word (0+1) :=
    ⟨fun i => ![i],fun w => w 0,fun _ => rfl,fun _ => by funext i; fin_cases i; rfl⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact e.sum_comp (fun j => ‖q j‖ ^ 2)

theorem read_norm : ‖read‖ ≤ 1 :=
  read.opNorm_le_bound zero_le_one fun q => by rw [norm_read,one_mul]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Hodge.Setting s E M)

theorem read_list (F : SlabField 0 1) (z : Base) (i : Fin 2) :
    read (H.list F z) i = CutTrace.first H F i z := by
  have he : (Fin.append (Fin.elim0 : Word 0) ![i] : Word 1) = ![i] := by
    funext j
    fin_cases j
    rfl
  rw [read_apply,Hodge.Setting.list,← he,Sharp.Frame.components_append,Tensor.oneForm_component]
  rfl

theorem second_list (F : SlabField 0 2) (z : Base) (i j : Fin 2) :
    H.list F z ![i,j] = CutTrace.second H F i j z := by
  have he : (Fin.append (Fin.elim0 : Word 0) ![i,j] : Word 2) = ![i,j] := by
    funext k
    fin_cases k <;> rfl
  rw [Hodge.Setting.list,← he,Sharp.Frame.components_append,Tensor.components_eq_evaluate,
    Subsingleton.elim ((H.e z.1 z.2).dualBasis ∘ Fin.elim0) Fin.elim0]
  exact value_two _ _

end Curvature.Optical.Massive.Correction.Bilinear
