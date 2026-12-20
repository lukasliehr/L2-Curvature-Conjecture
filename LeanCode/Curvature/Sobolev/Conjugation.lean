import Curvature.Sobolev.Complexification
import Curvature.Sobolev.Inclusion

/-!
# Reflection and conjugation in Fourier space

The real subspace from `st:fourier:Hs-def` is the fixed space for an
isometric real-linear involution on the single stored frequency class.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped ComplexConjugate Real SchwartzMap

namespace Curvature.Sobolev

namespace Complexified
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Complex conjugation in the fixed real basis. -/
def conjugate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Complexified E →ₗᵢ[ℝ] Complexified E where
  toFun z := WithLp.toLp 2 fun j ↦ conj (z j)
  map_add' z w := by ext; simp
  map_smul' c z := by ext; simp [Complex.real_smul]
  norm_map' z := by rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2 z]; simp

@[simp] theorem conjugate_apply (z : Complexified E) (j : Fin (Module.finrank ℝ E)) :
    conjugate E z j = conj (z j) := rfl

@[simp] theorem conjugate_conjugate (z : Complexified E) :
    conjugate E (conjugate E z) = z := by ext; simp

theorem conjugate_smul (c : ℂ) (z : Complexified E) :
    conjugate E (c • z) = conj c • conjugate E z := by ext; simp

variable [FiniteDimensional ℝ E]

@[simp] theorem conjugate_embed (u : E) : conjugate E (embed u) = embed u := by ext; simp

theorem conjugate_ofPair (u v : E) : conjugate E (ofPair u v) = ofPair u (-v) := by
  rw [ofPair, ofPair, map_add, conjugate_smul, Complex.conj_I, conjugate_embed,
    conjugate_embed, map_neg, smul_neg, neg_smul]

theorem realPart_eq_average (z : Complexified E) :
    embed (realPart E z) = (2 : ℝ)⁻¹ • (z + conjugate E z) := by
  ext j
  simp only [embed_apply, repr_realPart, PiLp.smul_apply, PiLp.add_apply, conjugate_apply,
    Complex.add_conj, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

theorem conjugate_eq_iff (z : Complexified E) :
    conjugate E z = z ↔ z ∈ Set.range (embed : E → Complexified E) := by
  constructor
  · intro h
    refine ⟨realPart E z, ?_⟩
    rw [realPart_eq_average, h, ← two_smul ℝ z, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · rintro ⟨u, rfl⟩
    exact conjugate_embed u

end Complexified

namespace Hs
open Complexified

variable {s : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The involution on stored `L²` classes, read through the real-linear
coordinate isometry `store`. -/
def reflectStar (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Hs s d (Complexified E) →L[ℝ] Hs s d (Complexified E) :=
  let U := (store s d (Complexified E)).toContinuousLinearEquiv
  let R := Lp.compMeasurePreservingₗᵢ ℝ Neg.neg
    (Measure.measurePreserving_neg (volume : Measure (Domain d))) (p := 2) (E := Complexified E)
  (U.symm.toContinuousLinearMap.restrictScalars ℝ) ∘L
    (conjugate E).toContinuousLinearMap.compLpL 2 volume ∘L R.toContinuousLinearMap ∘L
      U.toContinuousLinearMap.restrictScalars ℝ

theorem reflectStar_stored (f : Hs s d (Complexified E)) :
    (reflectStar E f).stored =ᵐ[volume] (fun ξ ↦ conjugate E (f.stored (-ξ))) := by
  let hn := Measure.measurePreserving_neg (volume : Measure (Domain d))
  let g := Lp.compMeasurePreserving _ hn f.stored
  have he : (reflectStar E f).stored =ᵐ[volume] (fun ξ ↦ conjugate E (g ξ)) :=
    (conjugate E).toContinuousLinearMap.coeFn_compLpL g
  refine he.trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f.stored hn] with ξ hξ
  exact congrArg (conjugate E) hξ

theorem frequency_reflectStar (f : Hs s d (Complexified E)) :
    (reflectStar E f).frequency =ᵐ[volume] (fun ξ ↦ conjugate E (f.frequency (-ξ))) := by
  filter_upwards [reflectStar_stored f] with ξ hξ
  rw [frequency, frequency, hξ, weight_neg, map_smul]

@[simp] theorem reflectStar_twice (f : Hs s d (Complexified E)) :
    reflectStar E (reflectStar E f) = f := by
  let hn := Measure.measurePreserving_neg (volume : Measure (Domain d))
  apply frequency_ext
  filter_upwards [frequency_reflectStar (reflectStar E f),
    hn.quasiMeasurePreserving.ae_eq_comp (frequency_reflectStar f)] with ξ hξ hξ'
  simp only [Function.comp_apply, neg_neg] at hξ'
  rw [hξ, hξ', conjugate_conjugate]

@[simp] theorem norm_reflectStar (f : Hs s d (Complexified E)) :
    ‖reflectStar E f‖ = ‖f‖ := by
  let hn := Measure.measurePreserving_neg (volume : Measure (Domain d))
  let g := Lp.compMeasurePreserving _ hn f.stored
  have he : ∀ᵐ ξ ∂volume, ‖(reflectStar E f).stored ξ‖ = ‖g ξ‖ := by
    filter_upwards [reflectStar_stored f, Lp.coeFn_compMeasurePreserving f.stored hn]
      with ξ hξ hξ'
    rw [hξ, LinearIsometry.norm_map]
    exact (congrArg norm hξ').symm
  change ‖(reflectStar E f).stored‖ = ‖f.stored‖
  exact (le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.ge))).trans
      (Lp.norm_compMeasurePreserving f.stored hn)

/-- The closed real subspace of Definition 4.25. -/
def realSpace (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (Hs s d (Complexified E)) :=
  LinearMap.ker (reflectStar E - ContinuousLinearMap.id ℝ _).toLinearMap

theorem mem_realSpace (f : Hs s d (Complexified E)) :
    f ∈ realSpace s d E ↔ reflectStar E f = f := by
  rw [realSpace, LinearMap.mem_ker]
  exact sub_eq_zero

theorem isClosed_realSpace : IsClosed (realSpace s d E : Set (Hs s d (Complexified E))) :=
  (reflectStar E - ContinuousLinearMap.id ℝ _).isClosed_ker

instance realSpaceComplete : CompleteSpace (realSpace s d E) :=
  @IsClosed.completeSpace_coe _ _ inferInstance _ isClosed_realSpace

/-- This instance is specific to the order-indexed complex Sobolev type. -/
instance realInner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    InnerProductSpace ℝ (Hs s d F) := InnerProductSpace.complexToReal

/-- Check membership by the symmetry of *any* unweighted representative. -/
theorem mem_realSpace_iff_ae (f : Hs s d (Complexified E))
    {h : Domain d → Complexified E} (hh : f.frequency =ᵐ[volume] h) :
    f ∈ realSpace s d E ↔ (fun ξ ↦ conjugate E (h (-ξ))) =ᵐ[volume] h := by
  let hn := Measure.measurePreserving_neg (volume : Measure (Domain d))
  have he : (reflectStar E f).frequency =ᵐ[volume] (fun ξ ↦ conjugate E (h (-ξ))) := by
    refine (frequency_reflectStar f).trans ?_
    filter_upwards [hn.quasiMeasurePreserving.ae_eq_comp hh] with ξ hξ
    exact congrArg (conjugate E) hξ
  rw [mem_realSpace]
  exact ⟨fun hfix ↦ he.symm.trans (hfix.symm ▸ hh),
    fun hs ↦ frequency_ext ((he.trans hs).trans hh.symm)⟩

/-- Averaging with the isometric involution gives a contractive real projection. -/
def projectReal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Hs s d (Complexified E) →L[ℝ] Hs s d (Complexified E) :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ + reflectStar E)

theorem projectReal_apply (f : Hs s d (Complexified E)) :
    projectReal E f = (2 : ℝ)⁻¹ • (f + reflectStar E f) := rfl

theorem projectReal_mem (f : Hs s d (Complexified E)) :
    projectReal E f ∈ realSpace s d E := by
  rw [mem_realSpace, projectReal_apply, map_smul, map_add, reflectStar_twice, add_comm]

theorem projectReal_fixed {f : Hs s d (Complexified E)} (hf : f ∈ realSpace s d E) :
    projectReal E f = f := by
  rw [projectReal_apply, (mem_realSpace f).mp hf, ← two_smul ℝ f,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem norm_projectReal_le (f : Hs s d (Complexified E)) : ‖projectReal E f‖ ≤ ‖f‖ := by
  rw [projectReal_apply, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹),
    inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2), two_mul]
  simpa only [norm_reflectStar] using norm_add_le f (reflectStar E f)

end Hs
end Curvature.Sobolev
