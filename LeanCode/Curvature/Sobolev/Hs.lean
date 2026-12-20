import Curvature.Sobolev.Weight

/-!
# The complex Hilbert Sobolev scale

`Hs s d E` stores exactly the class `a_d ^ s • 𝓕 f` in ordinary `L²`, as in
`st:fourier:Hs-def` (2). The order is part of the type. The frequency
representative, the embedding of Schwartz maps and changes of order
are explicit operations.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap Real ENNReal

namespace Curvature.Sobolev

abbrev L2Class (d : ℕ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 (volume : Measure (Domain d))

/-- The order-indexed copy of `L²` in Definition 4.25.
The stored class includes the weight even for negative orders. -/
structure Hs (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] where
  stored : L2Class d E

namespace Hs
variable {s r t : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E]

private def equiv (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] :
    Hs s d E ≃ L2Class d E where
  toFun := Hs.stored
  invFun := Hs.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : NormedAddCommGroup (Hs s d E) :=
  letI := (equiv s d E).addCommGroup
  NormedAddCommGroup.induced _ _ (equiv s d E).addEquiv (equiv s d E).injective

variable [InnerProductSpace ℂ E]

instance : InnerProductSpace ℂ (Hs s d E) :=
  letI := (equiv s d E).module ℂ
  InnerProductSpace.induced ((equiv s d E).linearEquiv ℂ)

/-- The weighted frequency coordinate `U_s` is an isometry onto all of `L²`. -/
def store (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Hs s d E ≃ₗᵢ[ℂ] L2Class d E where
  toLinearEquiv := (equiv s d E).linearEquiv ℂ
  norm_map' _ := rfl

instance [CompleteSpace E] : CompleteSpace (Hs s d E) :=
  (store s d E).toIsometryEquiv.completeSpace

/-- An unweighted frequency representative. It need not be square
integrable when the order is negative. -/
def frequency (f : Hs s d E) (ξ : Domain d) : E :=
  weight ξ ^ (-s) • f.stored ξ

theorem recover (f : Hs s d E) (ξ : Domain d) :
    weight ξ ^ s • f.frequency ξ = f.stored ξ := by
  rw [frequency, ← mul_smul, weight_cancel, one_smul]

theorem frequency_ext {f g : Hs s d E} (h : f.frequency =ᵐ[volume] g.frequency) :
    f = g := by
  apply (store s d E).injective
  change f.stored = g.stored
  apply Lp.ext
  filter_upwards [h] with ξ hξ
  rw [← recover, ← recover g, hξ]

/-- Every a.e. weighted-square-integrable representative determines a
unique element. No unweighted integrability is required. -/
theorem existsUnique_of_frequency {h : Domain d → E}
    (hh : MemLp (fun ξ ↦ weight ξ ^ s • h ξ) 2) :
    ∃! f : Hs s d E, f.frequency =ᵐ[volume] h := by
  let f : Hs s d E := ⟨hh.toLp _⟩
  have he : f.frequency =ᵐ[volume] h := by
    filter_upwards [hh.coeFn_toLp] with ξ hξ
    apply smul_right_injective E (Real.rpow_pos_of_pos (weight_pos ξ) s).ne'
    dsimp only
    rw [recover]
    exact hξ
  exact ⟨f, he, fun _ hg ↦ frequency_ext (hg.trans he.symm)⟩

theorem memLp_weighted (f : Hs s d E) :
    MemLp (fun ξ ↦ weight ξ ^ s • f.frequency ξ) 2 := by
  simp_rw [recover]
  exact Lp.memLp _

/-- TeX's first-slot-linear inner product has the stated weighted integral
on the entire completed space. -/
theorem pairing_eq_integral (f g : Hs s d E) :
    pairing ℂ f g =
       ∫ ξ, weight ξ ^ (2 * s) • pairing ℂ (f.frequency ξ) (g.frequency ξ) := by
  change inner ℂ g.stored f.stored = _
  rw [L2.inner_def]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  dsimp only
  rw [← recover g, ← recover f, ← Complex.coe_smul, ← Complex.coe_smul,
    inner_smul_left, inner_smul_right, pairing, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add (weight_pos ξ), two_mul, Complex.real_smul]

theorem norm_sq_eq_integral (f : Hs s d E) :
    ‖f‖ ^ 2 = ∫ ξ, weight ξ ^ (2 * s) * ‖f.frequency ξ‖ ^ 2 := by
  change ‖f.stored‖ ^ 2 = _
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  dsimp only
  rw [← norm_sq_eq_re_inner, ← recover f, norm_smul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) s).le,
    mul_pow, sq (weight ξ ^ s), ← Real.rpow_add (weight_pos ξ), two_mul]


theorem integrable_weighted_sq (f : Hs s d E) :
    Integrable fun ξ ↦ weight ξ ^ (2 * s) * ‖f.frequency ξ‖ ^ 2 := by
  have h := (memLp_two_iff_integrable_sq_norm f.memLp_weighted.1).mp f.memLp_weighted
  refine h.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) s).le,
    mul_pow, sq (weight ξ ^ s), ← Real.rpow_add (weight_pos ξ), two_mul]

theorem integrable_weighted_pair (f g : Hs s d E) :
    Integrable fun ξ ↦ weight ξ ^ (2 * s) • pairing ℂ (f.frequency ξ) (g.frequency ξ) := by
  refine (L2.integrable_inner (𝕜 := ℂ) g.stored f.stored).congr ?_
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  dsimp only
  rw [← recover g, ← recover f, ← Complex.coe_smul, ← Complex.coe_smul,
    inner_smul_left, inner_smul_right, pairing, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add (weight_pos ξ), two_mul, Complex.real_smul]

section Schwartz

/-- Embed the Schwartz core by taking the Fourier transform, multiplying by
the exact weight, and taking the `L²` class. -/
def ofSchwartz (s : ℝ) : 𝓢(Domain d, E) →L[ℂ] Hs s d E :=
  (store s d E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
  SchwartzMap.toLpCLM ℂ E 2 volume ∘L weightSchwartz s ∘L fourierCLM ℂ _

theorem ofSchwartz_stored (s : ℝ) (f : 𝓢(Domain d, E)) :
    (ofSchwartz s f).stored = (weightSchwartz s (𝓕 f)).toLp 2 := rfl

theorem ofSchwartz_injective [CompleteSpace E] (s : ℝ) :
    Function.Injective (ofSchwartz (d := d) (E := E) s) := by
  intro f g h
  have h' := congrArg Hs.stored h
  rw [ofSchwartz_stored, ofSchwartz_stored] at h'
  apply (fourierCLE ℂ 𝓢(Domain d, E)).injective
  apply (weightEquiv s).injective
  exact SchwartzMap.injective_toLp 2 volume h'

/-- The weighted Schwartz core is dense because both transformations before
taking the `L²` class are continuous linear equivalences of Schwartz space. -/
theorem dense_ofSchwartz [CompleteSpace E] (s : ℝ) :
    DenseRange (ofSchwartz (d := d) (E := E) s) := by
  let W := (fourierCLE ℂ 𝓢(Domain d, E)).trans (weightEquiv s)
  let L := SchwartzMap.toLpCLM ℝ (E := Domain d) E 2 volume
  have hd : DenseRange L := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  exact (store s d E).symm.surjective.denseRange.comp
    (hd.comp W.surjective.denseRange L.continuous) (store s d E).symm.continuous

theorem frequency_ofSchwartz (s : ℝ) (f : 𝓢(Domain d, E)) :
    (ofSchwartz s f).frequency =ᵐ[volume] (𝓕 f : 𝓢(Domain d, E)) := by
  filter_upwards [(weightSchwartz s (𝓕 f)).coeFn_toLp 2] with ξ hξ
  apply smul_right_injective E (Real.rpow_pos_of_pos (weight_pos ξ) s).ne'
  dsimp only
  rw [recover, ofSchwartz_stored, hξ, weightSchwartz_apply]

theorem norm_ofSchwartz_sq (s : ℝ) (f : 𝓢(Domain d, E)) :
    ‖ofSchwartz s f‖ ^ 2 = ∫ ξ, weight ξ ^ (2 * s) * ‖𝓕 f ξ‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [frequency_ofSchwartz s f] with ξ hξ using by rw [hξ]

end Schwartz
end Hs
end Curvature.Sobolev
