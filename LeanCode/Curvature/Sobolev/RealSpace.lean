import Curvature.Sobolev.Conjugation
import Curvature.Sobolev.TestAction

/-!
# Real Sobolev spaces

The projection onto the real space is the physical real-part projection
on the Schwartz core. Continuity then identifies all nonnegative-order
fixed points with real-valued physical classes, as in `st:fourier:Hs-def`.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped ComplexConjugate Real SchwartzMap

namespace Curvature.Sobolev
open Complexified

variable {s r : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem kernel_conj (x ξ : Domain d) :
    conj (kernel (2 * π) x ξ) = kernel (-2 * π) x ξ := by
  simp [kernel, ← Complex.exp_conj, mul_neg, neg_mul, map_ofNat]

/-- Reflection compensates exactly for conjugation of the kernel. -/
theorem fourier_conjugate (f : 𝓢(Domain d, Complexified E)) (ξ : Domain d) :
    𝓕 (SchwartzMap.postcompCLM (conjugate E).toContinuousLinearMap f) ξ =
      conjugate E (𝓕 f (-ξ)) := by
  let T := (conjugate E).toContinuousLinearMap
  have he : T (𝓕 f (-ξ)) = T (𝓕⁻ f ξ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe]
  change 𝓕 (SchwartzMap.postcompCLM T f) ξ = T (𝓕 f (-ξ))
  rw [he, (schwartz_integrals _ ξ).1, (schwartz_integrals f ξ).2,
    ← T.integral_comp_comm (integrable_kernel_smul f.integrable (2 * π) ξ)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  change kernel (-2 * π) x ξ • conjugate E (f x) = conjugate E (kernel (2 * π) x ξ • f x)
  rw [conjugate_smul, kernel_conj]

namespace Hs

theorem reflectStar_ofSchwartz (s : ℝ) (φ : 𝓢(Domain d, Complexified E)) :
    reflectStar E (ofSchwartz s φ) =
      ofSchwartz s (SchwartzMap.postcompCLM (conjugate E).toContinuousLinearMap φ) := by
  apply frequency_ext
  refine (frequency_reflectStar _).trans (Filter.EventuallyEq.trans ?_
    (frequency_ofSchwartz s _).symm)
  have hn := Measure.measurePreserving_neg (volume : Measure (Domain d))
  filter_upwards [hn.quasiMeasurePreserving.ae_eq_comp (frequency_ofSchwartz s φ)] with ξ hξ
  simp only [Function.comp_apply] at hξ
  rw [hξ, fourier_conjugate]

theorem lower_mem_realSpace (hrs : r ≤ s) {f : Hs s d (Complexified E)}
    (hf : f ∈ realSpace s d E) : lower hrs f ∈ realSpace r d E :=
  (mem_realSpace_iff_ae _ (frequency_lower hrs f)).mpr
    ((mem_realSpace_iff_ae f Filter.EventuallyEq.rfl).mp hf)

variable [FiniteDimensional ℝ E]

/-- Embedding real Schwartz maps in the common complexification. -/
def complexify : 𝓢(Domain d, E) →L[ℝ] 𝓢(Domain d, Complexified E) :=
  SchwartzMap.postcompCLM embed.toContinuousLinearMap

theorem complexify_fixed (s : ℝ) (φ : 𝓢(Domain d, E)) :
    ofSchwartz s (complexify φ) ∈ realSpace s d E := by
  rw [mem_realSpace, reflectStar_ofSchwartz]
  congr 1
  ext x : 1
  exact conjugate_embed (φ x)

theorem projectReal_ofSchwartz (s : ℝ) (φ : 𝓢(Domain d, Complexified E)) :
    projectReal E (ofSchwartz s φ) =
      ofSchwartz s (complexify (SchwartzMap.postcompCLM (realPart E) φ)) := by
  rw [projectReal_apply, reflectStar_ofSchwartz, ← map_add,
    ← ContinuousLinearMap.map_smul_of_tower]
  congr 1
  ext x : 1
  exact (realPart_eq_average (φ x)).symm

/-- The real core as a map into the closed subspace. -/
def ofRealSchwartz (s : ℝ) : 𝓢(Domain d, E) →L[ℝ] realSpace s d E :=
  (((ofSchwartz s).restrictScalars ℝ) ∘L complexify).codRestrict _ (complexify_fixed s)

theorem ofRealSchwartz_injective (s : ℝ) :
    Function.Injective (ofRealSchwartz (E := E) (d := d) s) := by
  intro φ ψ h
  have he : ofSchwartz s (complexify φ) = ofSchwartz s (complexify ψ) := congrArg Subtype.val h
  have hφ := ofSchwartz_injective s he
  ext x
  exact embed.injective (congrArg (fun u : 𝓢(Domain d, Complexified E) ↦ u x) hφ)

theorem norm_ofRealSchwartz_sq (s : ℝ) (φ : 𝓢(Domain d, E)) :
    ‖ofRealSchwartz s φ‖ ^ 2 = ∫ ξ, weight ξ ^ (2 * s) * ‖𝓕 (complexify φ) ξ‖ ^ 2 :=
  norm_ofSchwartz_sq s (complexify φ)

/-- Projecting the dense complex core gives precisely the dense real core. -/
theorem dense_ofRealSchwartz (s : ℝ) :
    DenseRange (ofRealSchwartz (E := E) (d := d) s) := by
  let P : Hs s d (Complexified E) →L[ℝ] realSpace s d E :=
    (projectReal E).codRestrict _ projectReal_mem
  have hp : Function.Surjective P :=
    fun u ↦ ⟨u.val, Subtype.ext (projectReal_fixed u.property)⟩
  have hd := hp.denseRange.comp (dense_ofSchwartz s) P.continuous
  have he : P ∘ ofSchwartz s =
      ofRealSchwartz s ∘ SchwartzMap.postcompCLM (realPart E) :=
    funext fun φ ↦ Subtype.ext (projectReal_ofSchwartz s φ)
  rw [he] at hd
  exact hd.of_comp

omit [FiniteDimensional ℝ E] in
theorem physical_reflectStar (hs : 0 ≤ s) (f : Hs s d (Complexified E)) :
    physical hs (reflectStar E f) =
      (conjugate E).toContinuousLinearMap.compLpL 2 volume (physical hs f) := by
  let C := (conjugate E).toContinuousLinearMap.compLpL 2 (volume : Measure (Domain d))
  let p := physical (d := d) (E := Complexified E) hs
  have he : p ∘ reflectStar E = C ∘ p := by
    apply (dense_ofSchwartz s).equalizer (p.continuous.comp (reflectStar E).continuous)
      (C.continuous.comp p.continuous)
    funext φ
    simp only [Function.comp_apply, p, reflectStar_ofSchwartz, physical_ofSchwartz]
    apply Lp.ext
    have hc := (conjugate E).toContinuousLinearMap.coeFn_compLpL (φ.toLp 2)
    filter_upwards [(SchwartzMap.postcompCLM (conjugate E).toContinuousLinearMap φ).coeFn_toLp 2,
      φ.coeFn_toLp 2, hc] with x hx hφ hC
    exact hx.trans ((congrArg (conjugate E) hφ).symm.trans hC.symm)
  exact congrFun he f

/-- Nonnegative-order fixed points are exactly the classes represented
almost everywhere by real physical values. -/
theorem mem_realSpace_iff_physical (hs : 0 ≤ s) (f : Hs s d (Complexified E)) :
    f ∈ realSpace s d E ↔
      ∀ᵐ x ∂volume, physical hs f x ∈ Set.range (embed : E → Complexified E) := by
  rw [mem_realSpace, ← (physical_injective hs).eq_iff, physical_reflectStar]
  have hc := (conjugate E).toContinuousLinearMap.coeFn_compLpL (physical hs f)
  constructor
  · intro he
    rw [he] at hc
    filter_upwards [hc] with x hx using (conjugate_eq_iff _).mp hx.symm
  · intro he
    apply Lp.ext
    filter_upwards [hc, he] with x hx he' using hx.trans ((conjugate_eq_iff _).mpr he')

end Hs
end Curvature.Sobolev
