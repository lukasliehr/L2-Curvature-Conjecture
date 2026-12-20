import Curvature.Sobolev.RealSpace

/-!
# The real and complex order-zero realizations

The boundary order in `st:fourier:Hs-def` (3) gives two isometric bijections.
On the real fixed space the value in the physical target really is real
almost everywhere, so real projection preserves the `L²` norm there.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap

namespace Curvature.Sobolev.Hs

section Complex
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def zeroEquiv (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : Hs 0 d E ≃ₗᵢ[ℂ] L2Class d E :=
  (store 0 d E).trans (Lp.fourierTransformₗᵢ (Domain d) E).symm

theorem physical_zero (f : Hs 0 d E) : physical le_rfl f = zeroEquiv d E f := by
  have he : lower le_rfl f = f := frequency_ext (frequency_lower le_rfl f)
  change 𝓕⁻ (lower le_rfl f).stored = _
  rw [he]
  rfl

theorem action_zero (f : Hs 0 d E) (φ : 𝓢(Domain d, ℂ)) :
    action 0 f φ = ∫ x, φ x • zeroEquiv d E f x := by
  have he : (zeroEquiv d E f : 𝓢'(Domain d, E)) = 𝓕⁻ (f.stored : 𝓢'(Domain d, E)) :=
    (Lp.fourierInv_toTemperedDistribution_eq f.stored).symm
  rw [← Lp.toTemperedDistribution_apply, he, TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply, action_stored]
  have hφ : reflectedTest 0 φ = 𝓕⁻ φ := by
    change weightSchwartz (-0) (𝓕⁻ φ) = _
    rw [neg_zero, weightSchwartz_zero]
  rw [hφ]

end Complex

section Real
open Complexified
variable {d : ℕ} {s : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The nonnegative-order real field, with no arbitrary choice of version. -/
def realPhysical (hs : 0 ≤ s) : realSpace s d E →L[ℝ] L2Class d E :=
  (realPart E).compLpL 2 volume ∘L
  (physical hs).restrictScalars ℝ ∘L (realSpace s d E).subtypeL

theorem realPhysical_embed (hs : 0 ≤ s) (f : realSpace s d E) :
    (fun x ↦ embed (realPhysical hs f x)) =ᵐ[volume] (physical hs f.val : L2Class d (Complexified E)) := by
  have hr := (mem_realSpace_iff_physical hs f.val).mp f.property
  have he : (realPhysical hs f : Domain d → E) =ᵐ[volume]
      (fun x ↦ realPart E (physical hs f.val x)) :=
    (realPart E).coeFn_compLpL (physical hs f.val)
  filter_upwards [hr, he] with x hx hx'
  obtain ⟨u, hu⟩ := hx
  rw [hx', ← hu, realPart_embed]

theorem realPhysical_injective (hs : 0 ≤ s) :
    Function.Injective (realPhysical (d := d) (E := E) hs) := by
  intro f g h
  apply Subtype.ext
  apply physical_injective hs
  apply Lp.ext
  exact (realPhysical_embed hs f).symm.trans (by rw [h]; exact realPhysical_embed hs g)

theorem realPhysical_norm (hs : 0 ≤ s) (f : realSpace s d E) :
    ‖realPhysical hs f‖ = ‖physical hs f.val‖ := by
  have he : ∀ᵐ x ∂volume, ‖realPhysical hs f x‖ = ‖physical hs f.val x‖ := by
    filter_upwards [realPhysical_embed hs f] with x hx
    rw [← hx, LinearIsometry.norm_map]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.ge))

theorem realPhysical_ofSchwartz (hs : 0 ≤ s) (φ : 𝓢(Domain d, E)) :
    realPhysical hs (ofRealSchwartz s φ) = φ.toLp 2 := by
  apply Lp.ext
  have he := realPhysical_embed hs (ofRealSchwartz s φ)
  change _ =ᵐ[volume] (physical hs (ofSchwartz s (complexify φ)) : L2Class d (Complexified E)) at he
  rw [physical_ofSchwartz] at he
  filter_upwards [he, (complexify φ).coeFn_toLp 2, φ.coeFn_toLp 2] with x hx he' hφ
  exact (embed.injective (hx.trans he')).trans hφ.symm

theorem realPhysical_zero_surjective :
    Function.Surjective (realPhysical (s := 0) (d := d) (E := E) le_rfl) := by
  intro g
  let G := embed.toContinuousLinearMap.compLpL 2 volume g
  let f := (zeroEquiv d (Complexified E)).symm G
  have he : physical le_rfl f = G := (physical_zero f).trans (LinearIsometryEquiv.apply_symm_apply _ G)
  have hg : (G : Domain d → Complexified E) =ᵐ[volume] (fun x ↦ embed (g x)) :=
    embed.toContinuousLinearMap.coeFn_compLpL g
  have hf : f ∈ realSpace 0 d E := by
    apply (mem_realSpace_iff_physical le_rfl f).mpr
    rw [he]
    filter_upwards [hg] with x hx using ⟨g x, hx.symm⟩
  let u : realSpace 0 d E := ⟨f, hf⟩
  refine ⟨u, Lp.ext ?_⟩
  have he' : (fun x ↦ embed (realPhysical le_rfl u x)) =ᵐ[volume] G :=
    he ▸ realPhysical_embed le_rfl u
  filter_upwards [he', hg] with x hx hx' using embed.injective (hx.trans hx')

/-- The order-zero fixed space and real `L²` are linearly isometric, including
the degenerate target and inputs of norm zero. -/
def realZeroEquiv (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : realSpace 0 d E ≃ₗᵢ[ℝ] L2Class d E :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (realPhysical le_rfl).toLinearMap
      norm_map' := fun f ↦ by
        change ‖realPhysical le_rfl f‖ = ‖f‖
        rw [realPhysical_norm, physical_zero, LinearIsometryEquiv.norm_map]
        rfl } realPhysical_zero_surjective

end Real
end Curvature.Sobolev.Hs
