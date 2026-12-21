import Curvature.Measure.Coarea.NullSetting.Product
import Curvature.Geometry.ChartInverse

/-!
# Differential of the space-time map of a graph family

For `st:fd030-3:clock`, the two intervals may be different.
Both carry the open-submanifold charts. Time components of
tangent vectors are real numbers in these charts.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Clock

open NormalFoliation (Data time space)
open NormalFoliation.Data (timeField)

local notation "R" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {J I : Opens ℝ} {f : J × M → I}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)


def graphMap (f : J × M → I) (q : J × M) : I × M := (f q,q.2)
def height (f : J × M → I) (q : J × M) : ℝ := (f q).val
def speed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (f : J × M → I) (q : J × M) :=
  mvfderiv 𝓘(ℝ,ℝ × E) (height f) q (timeField E q)

def slope (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (f : J × M → I) (q : J × M) (u : TangentSpace 𝓘(ℝ,E) q.2) :=
  mvfderiv 𝓘(ℝ,ℝ × E) (height f) q (0,u)

structure Ordered (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (f : J × M → I) : Prop where
  interval : (J : Set ℝ).OrdConnected
  smooth : ContMDiff 𝓘(ℝ,ℝ × E) R ∞ f
  positive : ∀ q, 0 < speed E f q

namespace Ordered
variable (h : Ordered E f)
include h

omit [FiniteDimensional ℝ E] [IsManifold S ∞ M] in
theorem graph_smooth : ContMDiff A A ∞ (graphMap f) := by
  rw [modelWithCornersSelf_prod]
  exact (show ContMDiff ((R).prod S) R ∞ f by rw [← modelWithCornersSelf_prod]; exact h.smooth).prodMk
    contMDiff_snd

omit [FiniteDimensional ℝ E] [IsManifold S ∞ M] in
theorem height_smooth : ContMDiff A R ∞ (height f) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mpr h.smooth

omit [FiniteDimensional ℝ E] in
theorem derivative (q : J × M) (u : TangentSpace A q) :
    mfderiv A A (graphMap f) q u = (mvfderiv A (height f) q u,(u : ℝ × E).2) := by
  have hh := h.graph_smooth.mdifferentiable (by simp) q
  have hd : MDifferentiableAt A R Coarea.ZeroShift.clock (graphMap f q) := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_subtype_val (I := R) (n := ∞) (U := I)).mdifferentiable (by simp) _ |>.comp _
      mdifferentiableAt_fst
  have hf := mfderiv_comp_apply q hd hh u
  have hs : MDifferentiableAt A S Prod.snd (graphMap f q) := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  have he := mfderiv_comp_apply q hs hh u
  change (mfderiv A A (graphMap f) q u : ℝ × E) = _
  apply Prod.ext
  · exact (Coarea.ZeroShift.clock_deriv (graphMap f q) _).symm.trans hf.symm
  · have eq (z : J × M) : mfderiv A S Prod.snd z u = (u : ℝ × E).2 := by
      erw [modelWithCornersSelf_prod,mfderiv_snd (I := R) (I' := S)]
      rfl
    have eq' (w : TangentSpace A (graphMap f q)) :
        mfderiv A S Prod.snd (graphMap f q) w = (w : ℝ × E).2 := by
      erw [modelWithCornersSelf_prod,mfderiv_snd (I := R) (I' := S)]
      rfl
    exact (eq' _).symm.trans (he.symm.trans (eq q))

omit [FiniteDimensional ℝ E] in
theorem block (q : J × M) (s : ℝ) (u : TangentSpace S q.2) :
    mfderiv A A (graphMap f) q (s,u) = (s * speed E f q + slope E f q u,u) := by
  rw [h.derivative]
  let y : TangentSpace A q := (s,u)
  let w : TangentSpace A q := (0,u)
  have he : y = s • timeField E q + w := NormalFoliation.split (y : ℝ × E)
  refine Prod.ext ?_ rfl
  change mvfderiv A (height f) q y = s * speed E f q + slope E f q u
  rw [he,map_add,map_smul]
  rfl

omit [FiniteDimensional ℝ E] in
theorem bijective_derivative (q : J × M) :
    Function.Bijective (mfderiv A A (graphMap f) q) := by
  have hp := (h.positive q).ne'
  constructor
  · rintro ⟨s,u⟩ ⟨t,v⟩ he
    rw [h.block,h.block] at he
    obtain ⟨he,rfl⟩ := Prod.mk.inj he
    rw [mul_right_cancel₀ hp (add_right_cancel he)]
  · rintro ⟨s,u⟩
    refine ⟨((s-slope E f q u)/speed E f q,u),?_⟩
    rw [h.block,div_mul_cancel₀ _ hp,sub_add_cancel]
    rfl

theorem local_diffeo : IsLocalDiffeomorph A A ∞ (graphMap f) :=
  fun q => chart_inverse (by simp) h.graph_smooth (h.bijective_derivative q)

end Ordered
end Curvature.Graph.Clock
