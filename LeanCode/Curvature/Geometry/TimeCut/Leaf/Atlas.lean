import Curvature.Geometry.TimeCut
import Curvature.Geometry.TimeCut.Parametrization.Restriction
import Curvature.Harmonic.SmallCarrier.Model

/-!
# The full level subtype on a cut

For `st:finite-P1:cauchy-restriction`, forgetting the proof that the
clock lies in K identifies each full leaf with its original counterpart.
Transport its atlas along this identification. The identity on points
then gives an actual diffeomorphism and preserves the induced metric.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut
open Harmonic (X)
open Temporal (Leaf)

variable {M : Type*} [TopologicalSpace M] {t : M → ℝ} {K J : Time.Domain}
    (hK : K.carrier ⊆ J.carrier)

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,X)

abbrev restricted (t : M → ℝ) (K : Time.Domain) : Cut t K → ℝ := t ∘ Subtype.val

def leafHomeomorph (s : K) :
    Leaf K (restricted t K) s ≃ₜ Leaf J t (K.inclusion hK s) where
  toFun p := ⟨p.val.val,p.property⟩
  invFun q := ⟨⟨q.val,show t q.val ∈ K.carrier from q.property.symm ▸ s.property⟩,q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable [∀ s : J, ChartedSpace X (Leaf J t s)]

@[implicit_reducible] def leafCharts :
    ∀ s : K, ChartedSpace X (Leaf K (restricted t K) s) :=
  fun s => Harmonic.SmallCarrier.inducedCharts (leafHomeomorph (t := t) hK s)

variable [∀ s : J, IsManifold S ∞ (Leaf J t s)]

theorem leafManifold : letI := leafCharts (t := t) hK
    ∀ s : K, IsManifold S ∞ (Leaf K (restricted t K) s) :=
  fun s => Harmonic.SmallCarrier.inducedManifold (leafHomeomorph (t := t) hK s)

def leafDiffeomorph (s : K) : letI := leafCharts (t := t) hK
    Diffeomorph S S (Leaf K (restricted t K) s) (Leaf J t (K.inclusion hK s)) ∞ :=
  Harmonic.SmallCarrier.inducedDiffeomorph (leafHomeomorph (t := t) hK s)

omit [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem inclusion_leaf (s : K) :
    (Subtype.val : Cut t K → M) ∘ Temporal.inclusion K (restricted t K) s =
      Temporal.inclusion J t (K.inclusion hK s) ∘ leafHomeomorph hK s := rfl

theorem leaf_chart (s : K) {χ : OpenPartialHomeomorph (Leaf J t (K.inclusion hK s)) X}
    (hχ : χ ∈ maximalAtlas S ∞ (Leaf J t (K.inclusion hK s))) :
    letI := leafCharts (t := t) hK
    (leafHomeomorph hK s).transOpenPartialHomeomorph χ ∈
      maximalAtlas S ∞ (Leaf K (restricted t K) s) := by
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  let e := leafDiffeomorph (t := t) hK s
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contMDiffOn_of_mem_maximalAtlas hχ).comp e.contMDiff.contMDiffOn
      (fun _ hx => hx)
  · exact e.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ)

namespace Structure
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    (C : Structure I t K)

theorem corestrict {B L N : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace L] [TopologicalSpace N] [ChartedSpace L N] {D : ModelWithCorners ℝ B L}
    {f : N → Cut t K} {n : ℕ∞ω} (hn : n ≤ ∞)
    (hf : ContMDiff D I n (Subtype.val ∘ f)) : letI := C.charts
    ContMDiff D R n f :=
  fun x => C.corestrictWithinAt hn (hf x)

end Structure
end Curvature.TimeCut
