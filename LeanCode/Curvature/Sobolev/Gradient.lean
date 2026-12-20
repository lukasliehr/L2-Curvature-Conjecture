import Curvature.Sobolev.IntegerOrder
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The exact first-order Sobolev norm

In `sc:fourier:hilbert-spaces` (e), the weak gradient is one vector-valued
`L²` class. Its norm is the square sum of the component norms.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped Real

namespace Curvature.Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [InnerProductSpace ℂ E] in
theorem l2_sq_integrable (f : L2Class d E) : Integrable fun x ↦ ‖f x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

theorem l2_gradient_norm_sq (g : L2Class d (Gradient d E)) (G : Fin d → L2Class d E)
    (hG : ∀ j, (G j : Domain d → E) =ᵐ[volume] (fun x ↦ g x j)) :
    ‖g‖ ^ 2 = ∑ j, ‖G j‖ ^ 2 := by
  rw [l2_norm_sq]
  simp_rw [l2_norm_sq]
  rw [← integral_finsetSum _ (fun j _ ↦ l2_sq_integrable (G j))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hG] with x hx
  simp only [gradient_norm_sq, hx]


theorem weak_gradient_components {f : L2Class d E} {g : L2Class d (Gradient d E)}
    (hg : HasWeakGradient ⊤ f g) :
    ∃ G : Fin d → L2Class d E, (∀ j, HasWeakDeriv volume ⊤ [axis j] f (G j)) ∧
      ‖g‖ ^ 2 = ∑ j, ‖G j‖ ^ 2 := by
  let G := fun j ↦ (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin d ↦ E) j).compLp g
  have he : ∀ j, (G j : Domain d → E) =ᵐ[volume] (fun x ↦ g x j) :=
    fun j ↦ (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin d ↦ E) j).coeFn_compLp g
  exact ⟨G, fun j ↦ (hg.2 j).congr Filter.EventuallyEq.rfl (ae_restrict_of_ae (he j).symm),
    l2_gradient_norm_sq g G he⟩

theorem single_coordinate_perm (j : Fin d) :
    ([axis j]).Perm (coordinateDirections (Pi.single j 1)) := by
  have he : multiplicity [j] = (Pi.single j 1 : MultiIndex d) := by
    funext i
    by_cases h : i = j
    · subst i
      simp [multiplicity]
    · simp [multiplicity, h, Ne.symm h]
  rw [← he]
  exact coordinateDirections_perm [j]

omit [InnerProductSpace ℂ E] in
theorem hasL2Partials_gradient [NormedSpace ℝ E] {f : L2Class d E} (h : HasL2Partials 1 f) :
    ∃ g : L2Class d (Gradient d E), HasWeakGradient ⊤ f g := by
  have hw (j : Fin d) : ∃ G : L2Class d E, HasWeakDeriv volume ⊤ [axis j] f G := by
    obtain ⟨G, hG⟩ := h (Pi.single j 1) (by simp)
    have he := (List.perm_singleton.mp (single_coordinate_perm j).symm).symm
    rw [he]
    exact ⟨_, hG⟩
  choose G hG using hw
  let g : Domain d → Gradient d E := fun x ↦ WithLp.toLp 2 (fun j ↦ G j x)
  have hg : MemLp g 2 := memLp_piLp_iff.mpr (fun j ↦ Lp.memLp (G j))
  refine ⟨hg.toLp _, ((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn _, ?_⟩
  intro j
  refine (hG j).congr Filter.EventuallyEq.rfl (ae_restrict_of_ae ?_)
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

theorem first_order_weight_sq (ξ : Domain d) (a : E) :
    ‖weight ξ • a‖ ^ 2 =
      ‖a‖ ^ 2 + ∑ j, ‖(2 * π * Complex.I) • (ξ j • a)‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (weight_pos ξ).le, mul_pow, weight_sq_coordinates,
    add_mul, one_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [norm_smul, mul_pow, Real.norm_eq_abs, mul_assoc]

variable [CompleteSpace E]

theorem Hs.norm_one_sq {u : Hs 1 d E} {g : L2Class d (Gradient d E)}
    (hg : HasWeakGradient ⊤ (Hs.physical zero_le_one u) g) :
    ‖u‖ ^ 2 = ‖Hs.physical zero_le_one u‖ ^ 2 + ‖g‖ ^ 2 := by
  let f := Hs.physical zero_le_one u
  obtain ⟨G, hG, he⟩ := weak_gradient_components hg
  have hj (j : Fin d) := (weak_coordinate_fourier j f (G j)).mp (hG j)
  have hu : ∀ᵐ ξ ∂volume, ‖u.stored ξ‖ ^ 2 =
      ‖(𝓕 f : L2Class d E) ξ‖ ^ 2 + ∑ j, ‖(𝓕 (G j) : L2Class d E) ξ‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr hj, Hs.fourier_physical zero_le_one u] with ξ hξ hξ'
    change (𝓕 f : L2Class d E) ξ = _ at hξ'
    rw [← u.recover ξ, Real.rpow_one, first_order_weight_sq]
    simp only [hξ, hξ']
  have hi (j : Fin d) (_ : j ∈ Finset.univ) := l2_sq_integrable (𝓕 (G j) : L2Class d E)
  change ‖u.stored‖ ^ 2 = ‖f‖ ^ 2 + _
  rw [he, l2_norm_sq, integral_congr_ae hu, integral_add (l2_sq_integrable _)
    (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  simp_rw [← l2_norm_sq, Lp.norm_fourier_eq]

theorem Hs.exists_gradient (u : Hs 1 d E) :
    ∃ g : L2Class d (Gradient d E), HasWeakGradient ⊤ (Hs.physical zero_le_one u) g := by
  have h (s : ℝ) (hs : 0 ≤ s) (h1 : s = (1 : ℕ)) (v : Hs s d E) :
      HasL2Partials 1 (Hs.physical hs v) := by
    subst s
    exact (Hs.mem_integer_iff 1 _).mp ⟨v, rfl⟩
  exact hasL2Partials_gradient (h 1 zero_le_one Nat.cast_one.symm u)

end Curvature.Sobolev
