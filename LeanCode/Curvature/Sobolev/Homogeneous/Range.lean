import Curvature.Sobolev.Homogeneous.Extension

/-!
# The range of the canonical homogeneous representative

The same approximation converges in L⁶ and in the L² gradient norm.
Consequently the canonical image consists precisely of L⁶ fields with
square-integrable weak gradient. The range carries the gradient norm.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Distributions ContDiff Topology

namespace Curvature.Sobolev.Homogeneous

variable (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [FiniteDimensional ℝ E]

theorem exists_preimage (f : L6 E) (g : Gradients E) (h : HasWeakGradient ⊤ f g) :
    ∃ x : Space 𝕜 E, J 𝕜 x = f ∧ x.val = g := by
  obtain ⟨v,hk,hc,ht⟩ := sobolev_three_approximation h (Lp.memLp g) (Or.inl (Lp.memLp f))
  let φ := fun n ↦ (⟨v n,hc n,hk n,subset_univ _⟩ : Test E)
  have hv : Tendsto (fun n ↦ testValue 𝕜 (φ n)) atTop (𝓝 f) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ zero_le) fun n ↦ ?_
    exact (eLpNorm_congr_ae ((testValue_ae 𝕜 (φ n)).sub EventuallyEq.rfl)).le.trans
      le_self_add
  have hg : Tendsto (fun n ↦ testGradient 𝕜 (φ n)) atTop (𝓝 g) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ zero_le) fun n ↦ ?_
    exact (eLpNorm_congr_ae ((testGradient_ae 𝕜 (φ n)).sub EventuallyEq.rfl)).le.trans
      le_add_self
  have he : g ∈ gradientClosure 𝕜 E :=
    mem_closure_of_tendsto hg (Eventually.of_forall fun n ↦ ⟨φ n,rfl⟩)
  let x : Space 𝕜 E := ⟨g,he⟩
  have hx : Tendsto (fun n ↦ ι 𝕜 (φ n)) atTop (𝓝 x) := tendsto_subtype_rng.mpr hg
  have hJ := ((J 𝕜).continuous.tendsto x).comp hx
  refine ⟨x, tendsto_nhds_unique ?_ hv, rfl⟩
  exact hJ.congr fun n ↦ J_ι 𝕜 (φ n)

theorem mem_range_iff (f : L6 E) :
    f ∈ LinearMap.range (J 𝕜).toLinearMap ↔ ∃ g : Gradients E, HasWeakGradient ⊤ f g := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,J_weak 𝕜 x⟩
  · rintro ⟨g,hg⟩
    obtain ⟨x,hx,_⟩ := exists_preimage 𝕜 f g hg
    exact ⟨x,hx⟩

theorem zero_of_gradient_zero (f : L6 E) (h : HasWeakGradient ⊤ f (0 : Gradients E)) :
    f = 0 := by
  obtain ⟨x,rfl,hx⟩ := exists_preimage ℝ f 0 h
  have hz : x = 0 := Subtype.ext hx
  rw [hz, map_zero]

omit [InnerProductSpace ℝ E] [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
  [FiniteDimensional ℝ E] in
theorem constant_zero (f : L6 E) {c : E} (he : ⇑f =ᵐ[volume] fun _ ↦ c) : c = 0 := by
  have hh := (memLp_const_iff (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by finiteness)).mp
    ((Lp.memLp f).ae_eq he)
  exact hh.resolve_right (by simp)

variable (E)

/-- The range as actual L⁶ classes, with the Hilbert norm induced by the
weak gradient. This separate type keeps the ambient L⁶ norm available. -/
def DotH1 := ↥(LinearMap.range (J 𝕜 (E := E)).toLinearMap)

instance : AddCommGroup (DotH1 𝕜 E) :=
  inferInstanceAs (AddCommGroup ↥(LinearMap.range (J 𝕜 (E := E)).toLinearMap))

instance : Module 𝕜 (DotH1 𝕜 E) :=
  inferInstanceAs (Module 𝕜 ↥(LinearMap.range (J 𝕜 (E := E)).toLinearMap))

def toCompletion : DotH1 𝕜 E ≃ₗ[𝕜] Space 𝕜 E :=
  (LinearEquiv.ofInjective (J 𝕜).toLinearMap (J_injective 𝕜)).symm

instance : NormedAddCommGroup (DotH1 𝕜 E) :=
  NormedAddCommGroup.induced _ _ (toCompletion 𝕜 E) (toCompletion 𝕜 E).injective

instance : InnerProductSpace 𝕜 (DotH1 𝕜 E) :=
  InnerProductSpace.induced (toCompletion 𝕜 E)

/-- The canonical map, now viewed as an isometric isomorphism onto its range. -/
def equivalence : Space 𝕜 E ≃ₗᵢ[𝕜] DotH1 𝕜 E :=
  (LinearIsometryEquiv.ofSurjective
    (⟨(toCompletion 𝕜 E).toLinearMap,fun _ ↦ rfl⟩ : DotH1 𝕜 E →ₗᵢ[𝕜] Space 𝕜 E)
    (toCompletion 𝕜 E).surjective).symm

instance : CompleteSpace (DotH1 𝕜 E) :=
  (equivalence 𝕜 E).toIsometryEquiv.completeSpace_iff.mp inferInstance

variable {𝕜 E}

namespace DotH1

def value (u : DotH1 𝕜 E) : L6 E :=
  (show ↥(LinearMap.range (J 𝕜 (E := E)).toLinearMap) from u).val

def gradient (u : DotH1 𝕜 E) : Gradients E := (toCompletion 𝕜 E u).val

theorem value_toCompletion (u : DotH1 𝕜 E) : J 𝕜 (toCompletion 𝕜 E u) = value u :=
  congrArg (fun z : ↥(LinearMap.range (J 𝕜 (E := E)).toLinearMap) ↦ z.val)
    ((toCompletion 𝕜 E).symm_apply_apply u)

theorem value_equivalence (x : Space 𝕜 E) :
    value (equivalence 𝕜 E x) = J 𝕜 x := by
  rw [← value_toCompletion]
  exact congrArg (J 𝕜) ((equivalence 𝕜 E).symm_apply_apply x)

theorem weak (u : DotH1 𝕜 E) : HasWeakGradient ⊤ (value u) (gradient u) := by
  rw [← value_toCompletion]
  exact J_weak 𝕜 _

theorem norm_gradient (u : DotH1 𝕜 E) : ‖gradient u‖ = ‖u‖ := rfl

theorem value_bound (u : DotH1 𝕜 E) : ‖value u‖ ≤ S₃ * ‖u‖ := by
  rw [← value_toCompletion]
  exact J_bound 𝕜 _

theorem inner_eq (u v : DotH1 𝕜 E) :
    pairing 𝕜 u v = ∫ x, ∑ j : Fin 3, pairing 𝕜 (gradient u x j) (gradient v x j) := by
  change inner 𝕜 (gradient v) (gradient u) = _
  rw [L2.inner_def]
  simp only [PiLp.inner_apply, pairing]

end DotH1

end Curvature.Sobolev.Homogeneous
