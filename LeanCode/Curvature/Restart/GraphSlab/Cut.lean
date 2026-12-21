import Curvature.Geometry.TimeCut.Leaf
import Curvature.WaveAtlas.GluedCauchy

/-!
# Transporting the causal speed through the time cut

This step of Lemma 134.15 uses the full tangent map through
both faces. The clock normal of the cut is mapped to the original
clock normal, so the same future test applies up to the boundary.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.TimeCut.Structure
open Causal
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {g₀ : BilinearField S Y}
    {c V : ℝ} {a b : ℝ} {D : Time.Domain} {γ : ℝ → M}
    {t : M → ℝ} {x : M → Y}
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] {K : Time.Domain}
    (C : Structure I t K) (hm : IsLorentzian I g) (ht : ContMDiff I R 1 t)

local notation "A₄" => 𝓡∂ 4

include hm ht
theorem map_future (p : Cut t K) : letI := C.charts
    ∀ v : TangentSpace A₄ p,
      Future A₄ (C.metric g) (Curvature.normal A₄ (C.metric g) (restricted t K)) p v →
      Future I g (Curvature.normal I g t) p.val (mfderiv A₄ I Subtype.val p v) := by
  letI := C.charts
  intro v hv
  refine ⟨?_,hv.causal,?_⟩
  · intro he
    exact hv.nonzero ((C.invertible p).injective (he.trans (map_zero _).symm))
  rw [← C.normal hm ht p]
  exact hv.directed

omit [IsManifold S ∞ Y] in
theorem speed_bound (hx : ContMDiff I S 1 x) (hb : SpeedBound I g t g₀ x V) :
    letI := C.charts
    SpeedBound A₄ (C.metric g) (restricted t K) g₀ (x ∘ Subtype.val) V := by
  letI := C.charts
  letI := C.manifold
  intro p v hv
  have hh := hb _ _ (C.map_future hm ht p v hv)
  have he := C.smooth.mdifferentiable (by simp) p
  have h₁ := mfderiv_comp_apply p (hx.mdifferentiable (by simp) p.val) he v
  have h₂ : mvfderiv A₄ (restricted t K) p v =
      mvfderiv I t p.val (mfderiv A₄ I Subtype.val p v) :=
    mfderiv_comp_apply p (ht.mdifferentiable (by simp) p.val) he v
  dsimp only
  rw [h₂,h₁]
  exact hh

end Curvature.TimeCut.Structure
