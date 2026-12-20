import Curvature.Sobolev.Homogeneous.Range

/-!
# Homogeneous completion and the H¹ to L⁶ corollary

The Hilbert completion uses the closed range of test gradients. Its
canonical L⁶ representative and the corresponding weak gradient are
identified simultaneously, for real and complex scalar fields.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace Curvature.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Domain 3 → E} {G : Domain 3 → Gradient 3 E}

/-- The inhomogeneous assumption implies the radial alternative in 4.35. -/
theorem memLp_radialQuotient (hf : MemLp f 2) : MemLp (radialQuotient f) 2 := by
  let w := fun x : Domain 3 ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹
  have hw : Continuous w := by unfold w; fun_prop (disch := intros; positivity)
  have he (x) : ‖w x‖ ≤ 1 := by
    unfold w
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))
  exact hf.of_le (hw.aestronglyMeasurable.smul hf.1) (Eventually.of_forall fun x ↦ by
    change ‖w x • f x‖ ≤ ‖f x‖
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (he x))

namespace Homogeneous

variable (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [FiniteDimensional ℝ E]

/-- Class membership on actual representatives, with both a.e. identities. -/
theorem exists_representative (h : HasWeakGradient ⊤ f G) (hf : MemLp f 6)
    (hg : MemLp G 2) :
    ∃ u : DotH1 𝕜 E, (u.value : Domain 3 → E) =ᵐ[volume] f ∧
      (u.gradient : Domain 3 → Gradient 3 E) =ᵐ[volume] G := by
  have hw : HasWeakGradient ⊤ (hf.toLp f) (hg.toLp G) := by
    refine ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun j ↦ ?_⟩
    refine (h.2 j).congr (ae_restrict_of_ae hf.coeFn_toLp.symm) (ae_restrict_of_ae ?_)
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  obtain ⟨x,hx,hg'⟩ := exists_preimage 𝕜 _ _ hw
  refine ⟨equivalence 𝕜 E x,?_,?_⟩
  · rw [DotH1.value_equivalence,hx]
    exact hf.coeFn_toLp
  · have he : (equivalence 𝕜 E x).gradient = hg.toLp _ :=
      (congrArg Subtype.val ((equivalence 𝕜 E).symm_apply_apply x)).trans hg'
    rw [he]
    exact hg.coeFn_toLp

theorem DotH1.zero_iff_gradient_zero (u : DotH1 𝕜 E) :
    u = 0 ↔ u.gradient = 0 := by
  conv_lhs => rw [← norm_eq_zero]
  conv_rhs => rw [← norm_eq_zero, u.norm_gradient]

theorem DotH1.constant (u : DotH1 𝕜 E) {c : E}
    (h : (u.value : Domain 3 → E) =ᵐ[volume] fun _ ↦ c) : c = 0 :=
  constant_zero u.value h

/-- `st:fourier:H1-L6` for the given tuple of weak partial derivatives. -/
theorem h1_l6 (hf : MemLp f 2)
    (hw : ∀ j, HasWeakDeriv volume ⊤ [axis j] f (fun x ↦ G x j))
    (hg : ∀ j, MemLp (fun x ↦ G x j) 2) :
    MemLp f 6 ∧ eLpNorm f 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm G 2 volume ∧
    ∃ u : DotH1 𝕜 E, (u.value : Domain 3 → E) =ᵐ[volume] f ∧
      (u.gradient : Domain 3 → Gradient 3 E) =ᵐ[volume] G := by
  have h : HasWeakGradient ⊤ f G :=
    ⟨(hf.locallyIntegrable (by norm_num)).locallyIntegrableOn _, hw⟩
  have hG : MemLp G 2 := memLp_piLp_iff.mpr hg
  obtain ⟨h6,hb⟩ := sobolev_three h hG (Or.inr (memLp_radialQuotient hf))
  exact ⟨h6,hb,exists_representative 𝕜 h h6 hG⟩

/-- The same result when each weak partial is supplied separately. -/
theorem h1_l6_of_partials (hf : MemLp f 2)
    (hw : ∀ j : Fin 3, ∃ v, HasWeakDeriv volume ⊤ [axis j] f v ∧ MemLp v 2) :
    ∃ G : Domain 3 → Gradient 3 E, HasWeakGradient ⊤ f G ∧ MemLp G 2 ∧
      MemLp f 6 ∧ eLpNorm f 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm G 2 volume ∧
      ∃ u : DotH1 𝕜 E, (u.value : Domain 3 → E) =ᵐ[volume] f ∧
        (u.gradient : Domain 3 → Gradient 3 E) =ᵐ[volume] G := by
  choose v hv hm using hw
  let g := fun x ↦ (WithLp.toLp 2 fun j ↦ v j x : Gradient 3 E)
  exact ⟨g, ⟨(hf.locallyIntegrable (by norm_num)).locallyIntegrableOn _,hv⟩,
    memLp_piLp_iff.mpr hm, h1_l6 𝕜 (G := g) hf hv hm⟩

end Homogeneous
end Curvature.Sobolev
