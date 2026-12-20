import Curvature.Geometry.AlongMap.Model
import Curvature.Geometry.AtlasConnection

/-!
# Fields and parameter derivatives in the maximal atlas

A field at a parameter point is in the actual tangent space over the
map value. The coordinate functions are total representatives and only
their germs at chart preimages are used.
-/

open Filter Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.AlongMap

open Chart Atlas

variable {P E M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, P)

abbrev Field (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (H : P → M) := ∀ x : P, TangentSpace 𝓘(ℝ, E) (H x)

variable {H : P → M} {V : Field E H} {χ ξ : OpenPartialHomeomorph M E}
    {x s t a : P} {O : Set P}

def coords (χ : OpenPartialHomeomorph M E) (V : Field E H) (x : P) : E :=
  mfderiv I I χ (H x) (V x)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem coords_eq (hχ : χ ∈ maximalAtlas I ∞ M) (hx : H x ∈ χ.source) (V : Field E H) :
    coords χ V x = differential hχ hx (V x) := rfl

def velocity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (H : P → M) (a : P) : Field E H := fun x => mfderiv J 𝓘(ℝ,E) H x a

def ContinuousAlong (O : Set P) (V : Field E H) : Prop :=
  ∀ χ ∈ maximalAtlas I ∞ M, ContinuousOn (coords χ V) (O ∩ H ⁻¹' χ.source)

def Regular (O : Set P) (a : P) (V : Field E H) : Prop :=
  ∀ χ ∈ maximalAtlas I ∞ M, ∀ x ∈ O, H x ∈ χ.source → RegularAt a (coords χ V) x

def Mixed (O : Set P) (s t : P) (V : Field E H) : Prop :=
  ∀ χ ∈ maximalAtlas I ∞ M, ∀ x ∈ O, H x ∈ χ.source → MixedAt s t (coords χ V) x

def MixedMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (O : Set P) (s t : P) (H : P → M) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ x ∈ O, H x ∈ χ.source → MixedAt s t (χ ∘ H) x

theorem Regular.continuous (hV : Regular O a V) : ContinuousAlong O V :=
  fun χ hχ x hx => (hV χ hχ x hx.1 hx.2).continuous.continuousWithinAt

theorem Mixed.left (hV : Mixed O s t V) : Regular O s V :=
  fun χ hχ x hx h => (hV χ hχ x hx h).left

theorem Mixed.right (hV : Mixed O s t V) : Regular O t V :=
  fun χ hχ x hx h => (hV χ hχ x hx h).right

theorem Mixed.symm (hV : Mixed O s t V) : Mixed O t s V :=
  fun χ hχ x hx h => (hV χ hχ x hx h).symm

theorem MixedMap.symm (hH : MixedMap E O s t H) : MixedMap E O t s H :=
  fun χ hχ x hx h => (hH χ hχ x hx h).symm

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem change_smooth (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hx : H x ∈ χ.source) (hx' : H x ∈ ξ.source) :
    ContDiffAt ℝ ∞ (ξ ∘ χ.symm) (χ (H x)) :=
  (smooth_change hχ hξ).contDiffAt ((χ.isOpen_inter_preimage_symm ξ.open_source).mem_nhds
    ⟨χ.map_source hx,show χ.symm (χ (H x)) ∈ ξ.source by rwa [χ.left_inv hx]⟩)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem coords_change (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hx : H x ∈ χ.source) (hx' : H x ∈ ξ.source) (V : Field E H) :
    fderiv ℝ (ξ ∘ χ.symm) (χ (H x)) (coords χ V x) = coords ξ V x := by
  rw [coords_eq hχ hx, coords_eq hξ hx', transition_apply hχ hx hξ hx',
    ContinuousLinearEquiv.symm_apply_apply]

omit [NormedSpace ℝ P] in
theorem coords_change_germ (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hx : H x ∈ χ.source) (hx' : H x ∈ ξ.source) (hH : ContinuousAt H x) (V : Field E H) :
    coords ξ V =ᶠ[𝓝 x] fun y => fderiv ℝ (ξ ∘ χ.symm) (χ (H y)) (coords χ V y) := by
  filter_upwards [hH.preimage_mem_nhds (χ.open_source.mem_nhds hx),
    hH.preimage_mem_nhds (ξ.open_source.mem_nhds hx')] with y hy hy'
  exact (coords_change hχ hξ hy hy' V).symm

theorem change_mixed_map (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hx : H x ∈ χ.source) (hx' : H x ∈ ξ.source) (hH : ContinuousAt H x)
    (hm : MixedAt s t (χ ∘ H) x) : MixedAt s t (ξ ∘ H) x := by
  have hd := (change_smooth hχ hξ hx hx').of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  refine (hm.comp hd).congr ?_
  filter_upwards [hH.preimage_mem_nhds (χ.open_source.mem_nhds hx)] with y hy
  simp only [Function.comp_apply,χ.left_inv hy]

theorem change_regular (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hx : H x ∈ χ.source) (hx' : H x ∈ ξ.source) (hH : ContinuousAt H x)
    (hm : RegularAt a (χ ∘ H) x) (hV : RegularAt a (coords χ V) x) :
    RegularAt a (coords ξ V) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (ξ ∘ χ.symm)) (χ (H x)) :=
    (change_smooth hχ hξ hx hx').fderiv_right (by
      simpa only [one_add_one_eq_two, Nat.cast_ofNat] using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  exact ((hm.comp hd).apply hV).congr (coords_change_germ hχ hξ hx hx' hH V)

theorem change_mixed (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hx : H x ∈ χ.source) (hx' : H x ∈ ξ.source) (hH : ContinuousAt H x)
    (hm : MixedAt s t (χ ∘ H) x) (hV : MixedAt s t (coords χ V) x) :
    MixedAt s t (coords ξ V) x := by
  have hd : ContDiffAt ℝ 2 (fderiv ℝ (ξ ∘ χ.symm)) (χ (H x)) :=
    (change_smooth hχ hξ hx hx').fderiv_right (by
      convert! ENat.natCast_le_of_coe_top_le_withTop le_rfl 3 using 1)
  exact ((hm.comp hd).apply hV).congr (coords_change_germ hχ hξ hx hx' hH V)

theorem chart_c1 (hχ : χ ∈ maximalAtlas I ∞ M) (hx : H x ∈ χ.source)
    (hH : ContMDiffAt J I 1 H x) : ContDiffAt ℝ 1 (χ ∘ H) x :=
  contMDiffAt_iff_contDiffAt.mp
    (((contMDiffAt_of_mem_maximalAtlas hχ hx).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp _ hH)

theorem coords_velocity (hχ : χ ∈ maximalAtlas I ∞ M) (hx : H x ∈ χ.source)
    (hH : ContMDiffAt J I 1 H x) (a : P) :
    coords χ (velocity E H a) x = part a (χ ∘ H) x := by
  rw [part, (chart_c1 hχ hx hH).differentiableAt (by simp) |>.lineDeriv_eq_fderiv,
    ← mfderiv_eq_fderiv, mfderiv_comp _ ((contMDiffAt_of_mem_maximalAtlas hχ hx).mdifferentiableAt
      (by simp)) (hH.mdifferentiableAt (by simp))]
  rfl

theorem coords_velocity_germ (hχ : χ ∈ maximalAtlas I ∞ M) (hx : H x ∈ χ.source)
    (ho : IsOpen O) (hoₓ : x ∈ O) (hH : ContMDiffOn J I 1 H O) (a : P) :
    coords χ (velocity E H a) =ᶠ[𝓝 x] part a (χ ∘ H) := by
  have h₀ := hH.contMDiffAt (ho.mem_nhds hoₓ)
  filter_upwards [h₀.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hx),
    ho.mem_nhds hoₓ] with y hy hy'
  exact coords_velocity hχ hy (hH.contMDiffAt (ho.mem_nhds hy')) a

end Curvature.AlongMap
