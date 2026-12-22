import Curvature.Optical.Hodge.Analysis.Weak

/-!
# Local uniqueness of the weak frame derivative

For `st:fd112-2:frame`, the classical gradient is initially only
locally integrable. This is the test separation argument of
`Hodge.Setting.WeakGradient.unique` in `Hodge/Analysis/Weak.lean`,
with local integrability in place of its two global bounds.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Distributions
noncomputable section

namespace Curvature.Optical.Hodge.Setting
open Sharp (X time slab openSlab slab_open)
open Sobolev (L2Class HasWeakDeriv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Setting s E M) {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

local notation "V" => Components 𝕜 r
local notation "W" => Gradient 𝕜 r
local notation "D" => ℝ × X

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {H} {u u' : ℝ × X → Components 𝕜 r} {w w' : ℝ × X → Gradient 𝕜 r}

theorem WeakGradient.unique_local (h : H.WeakGradient u w) (h' : H.WeakGradient u w')
    (hw : LocallyIntegrableOn w (openSlab s) volume)
    (hw' : LocallyIntegrableOn w' (openSlab s) volume) : w =ᵐ[slab s] w' := by
  have hsub : (openSlab s : Set D) ⊆ ClosedData.cylinder 0 s X :=
    fun _ hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  let v := fun z => H.J z • (w z - w' z)
  have hi : LocallyIntegrableOn v (openSlab s) volume := by
    exact LocallyIntegrableOn.continuousOn_smul (openSlab s).isOpen.isLocallyClosed
      (hw.sub hw')
      (H.J_smooth.continuousOn.mono hsub)
  have hv : v =ᵐ[slab s] 0 := by
    rw [slab_open]
    apply Sobolev.test_separation hi
    intro φ
    rw [Sobolev.test_integral_eq]
    refine integral_eq_zero_of_forall_integral_inner_eq_zero 𝕜 _
      (Sobolev.integrable_test_smul hi φ) ?_
    intro c
    let Z : 𝓓(openSlab s,W) := TestFunction.postcompCLM
      (ContinuousLinearMap.toSpanSingleton ℝ c) φ
    have hZ (z) : Z z = φ z • c := rfl
    have he : (fun z => ⟪c,φ z • v z⟫_𝕜) = fun z =>
        H.J z • ⟪Z z,w z⟫_𝕜 - H.J z • ⟪Z z,w' z⟫_𝕜 := by
      funext z
      simp only [v,hZ,inner_smul_left_eq_smul,inner_smul_right_eq_smul,inner_sub_right,smul_sub]
      rw [smul_comm (φ z) (H.J z),smul_comm (φ z) (H.J z)]
    rw [he]
    have hzero (z : D) (hz : z ∉ (openSlab s : Set D)) :
        H.J z • ⟪Z z,w z⟫_𝕜 - H.J z • ⟪Z z,w' z⟫_𝕜 = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport Z from fun hh => hz (Z.tsupport_subset hh)),
        inner_zero_left,inner_zero_left,smul_zero,sub_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← slab_open,
      integral_sub (h Z).1 (h' Z).1, (h Z).2.2, (h' Z).2.2, sub_self]
  rw [slab_open] at hv ⊢
  filter_upwards [hv,ae_restrict_mem (openSlab s).isOpen.measurableSet] with z hz hmem
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (H.J_pos (hsub hmem)).ne')

end Curvature.Optical.Hodge.Setting
