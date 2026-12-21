import Curvature.Geometry.AtlasConnection
import Curvature.Geometry.NormalFoliation.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Product charts for the normal foliation

`st:geometry:normal-foliation`. Time lives on the actual open interval
subtype. Its points provide the total inverse representatives for the
product charts, so no nonemptiness assumption on the interval is needed.
-/

open Filter Set Module Manifold IsManifold Bundle TopologicalSpace
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {I : Opens ℝ}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

/-- Use the product atlas with the identity product model, within this
namespace. Mathlib tags the product model by `ModelProd`. -/
scoped instance productSpace (I : Opens ℝ) : ChartedSpace (ℝ × E) (I × M) :=
  prodChartedSpace ℝ I E M

scoped instance productManifold [IsManifold S ∞ M] (I : Opens ℝ) :
    IsManifold A ∞ (I × M) := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold (𝓘(ℝ,ℝ).prod S) ∞ (I × M))

theorem time_source (t : I) : (chartAt ℝ t).source = univ := by
  rw [Opens.chartAt_eq]
  simp [mfld_simps]

theorem time_target (t : I) : (chartAt ℝ t).target = (I : Set ℝ) := by
  rw [Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_def]
  simp [mfld_simps]

def box (t : I) (χ : OpenPartialHomeomorph M E) := (chartAt ℝ t).prod χ

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem box_source (t : I) (χ : OpenPartialHomeomorph M E) :
    (box t χ).source = (univ : Set I) ×ˢ χ.source := by
  change (chartAt ℝ t).source ×ˢ χ.source = _
  rw [time_source]

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem box_target (t : I) (χ : OpenPartialHomeomorph M E) :
    (box t χ).target = (I : Set ℝ) ×ˢ χ.target := by
  change (chartAt ℝ t).target ×ˢ χ.target = _
  rw [time_target]

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem box_apply (t : I) (χ : OpenPartialHomeomorph M E) (q : I × M) :
    box t χ q = (q.1.val,χ q.2) := rfl

omit [NormedSpace ℝ E] in
theorem box_preferred (q : I × M) :
    box q.1 (chartAt E q.2) = chartAt (ℝ × E) q := rfl

theorem leaf_embedding (t : I) : Topology.IsEmbedding (fun x : M => (t,x)) :=
  Topology.IsEmbedding.of_comp (continuous_const.prodMk continuous_id) continuous_snd
    Topology.IsEmbedding.id

theorem leaf_smooth (t : I) : ContMDiff S A ∞ (fun x : M => (t,x)) := by
  rw [modelWithCornersSelf_prod]
  exact (contMDiff_const (I' := 𝓘(ℝ,ℝ)) (c := t)).prodMk contMDiff_id

theorem leaf_deriv (t : I) (x : M) (v : TangentSpace S x) :
    mfderiv S A (fun y => (t,y)) x v = (0,v) := by
  erw [modelWithCornersSelf_prod,
    mfderiv_prod_right (I := 𝓘(ℝ,ℝ)) (I' := S) (x₀ := t) (y₀ := x)]
  rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M] {χ : OpenPartialHomeomorph M E}

theorem box_atlas (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) :
    box t χ ∈ maximalAtlas A ∞ (I × M) := by
  have ht := chart_mem_maximalAtlas (I := 𝓘(ℝ,ℝ)) (n := ∞) t
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · have h := (contMDiffOn_of_mem_maximalAtlas ht).prodMap (contMDiffOn_of_mem_maximalAtlas hχ)
    rw [modelWithCornersSelf_prod]
    erw [← chartedSpaceSelf_prod]
    exact h
  · have h := (contMDiffOn_symm_of_mem_maximalAtlas ht).prodMap
      (contMDiffOn_symm_of_mem_maximalAtlas hχ)
    rw [modelWithCornersSelf_prod]
    erw [← chartedSpaceSelf_prod]
    exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem box_deriv (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) {q : I × M}
    (hq : q ∈ (box t χ).source) (v : TangentSpace A q) :
    Atlas.differential (box_atlas t hχ) hq v =
      ((v : ℝ × E).1,Atlas.differential hχ hq.2 (v : ℝ × E).2) := by
  have ht := chart_mem_maximalAtlas (I := 𝓘(ℝ,ℝ)) (n := ∞) t
  have hd := mfderiv_prodMap (p := q)
    ((contMDiffAt_of_mem_maximalAtlas ht hq.1).mdifferentiableAt (by simp))
    ((contMDiffAt_of_mem_maximalAtlas hχ hq.2).mdifferentiableAt (by simp))
  have hi : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (chartAt ℝ t) q.1 = ContinuousLinearMap.id ℝ _ :=
    mfderiv_extChartAt_self
  rw [hi] at hd
  rw [Atlas.differential_apply]
  erw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, hd]
  rfl

end Curvature.NormalFoliation
