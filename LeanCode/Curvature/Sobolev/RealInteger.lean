import Curvature.Sobolev.IntegerOrder
import Curvature.Sobolev.OrderZero

/-!
# Real weak derivatives on the Fourier side

Transport `sc:fourier:plancherel` (b)–(c) through the same isometric inclusion
of real data and all their derivatives. Projection gives an actual real weak
derivative. Uniqueness forces its image to equal the complex derivative.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped Real

namespace Curvature.Sobolev
open Complexified

variable {d m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- A fixed real-linear inclusion on physical classes at every order. -/
def embedL2 : L2Class d E →L[ℝ] L2Class d (Complexified E) :=
  embed.toContinuousLinearMap.compLpL 2 volume

theorem embedL2_ae (f : L2Class d E) :
    (embedL2 f : Domain d → Complexified E) =ᵐ[volume] (fun x ↦ embed (f x)) :=
  embed.toContinuousLinearMap.coeFn_compLpL f

@[simp] theorem norm_embedL2 (f : L2Class d E) : ‖embedL2 f‖ = ‖f‖ := by
  have he : ∀ᵐ x ∂volume, ‖embedL2 f x‖ = ‖f x‖ := by
    filter_upwards [embedL2_ae f] with x hx
    rw [hx, LinearIsometry.norm_map]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.ge))

theorem embedL2_injective : Function.Injective (embedL2 (d := d) (E := E)) := by
  intro f g h
  apply Lp.ext
  filter_upwards [embedL2_ae f, embedL2_ae g] with x hx hy
  exact embed.injective (hx.symm.trans ((congrArg (fun z : L2Class d (Complexified E) ↦ z x) h).trans hy))

theorem weakDeriv_embedL2_iff (vs : List (Domain d)) (f g : L2Class d E) :
    HasWeakDeriv volume ⊤ vs (embedL2 f) (embedL2 g) ↔ HasWeakDeriv volume ⊤ vs f g := by
  rw [← weakDeriv_embed_iff (vs := vs) (μ := volume) (Ω := ⊤) (f := ⇑f) (g := ⇑g)]
  have he : (embedL2 f : Domain d → Complexified E) =ᵐ[volume.restrict Set.univ] (fun x ↦ embed (f x)) :=
    ae_restrict_of_ae (embedL2_ae f)
  have he' : (embedL2 g : Domain d → Complexified E) =ᵐ[volume.restrict Set.univ] (fun x ↦ embed (g x)) :=
    ae_restrict_of_ae (embedL2_ae g)
  exact ⟨fun h ↦ h.congr he he', fun h ↦ h.congr he.symm he'.symm⟩

theorem exists_real_derivative {vs : List (Domain d)} {f : L2Class d E}
    {G : L2Class d (Complexified E)} (h : HasWeakDeriv volume ⊤ vs (embedL2 f) G) :
    ∃ g : L2Class d E, HasWeakDeriv volume ⊤ vs f g ∧ embedL2 g = G := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let g := (realPart E).compLpL 2 volume G
  have hf : (realPart E ∘ (embedL2 f : Domain d → Complexified E)) =ᵐ[volume] f := by
    filter_upwards [embedL2_ae f] with x hx
    rw [Function.comp_apply, hx, realPart_embed]
  have hg : (g : Domain d → E) =ᵐ[volume] (realPart E ∘ (G : Domain d → Complexified E)) :=
    (realPart E).coeFn_compLpL G
  have hd : HasWeakDeriv volume ⊤ vs f g :=
    (h.postcomp (realPart E)).congr (ae_restrict_of_ae hf) (ae_restrict_of_ae hg.symm)
  refine ⟨g, hd, Lp.ext ?_⟩
  have he := ((weakDeriv_embedL2_iff vs f g).mpr hd).unique h
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using he

theorem exists_weakDeriv_embedL2_iff (vs : List (Domain d)) (f : L2Class d E) :
    (∃ g : L2Class d E, HasWeakDeriv volume ⊤ vs f g) ↔
      ∃ G : L2Class d (Complexified E), HasWeakDeriv volume ⊤ vs (embedL2 f) G := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, (weakDeriv_embedL2_iff vs f g).mpr hg⟩
  · rintro ⟨G, hG⟩
    obtain ⟨g, hg, _⟩ := exists_real_derivative hG
    exact ⟨g, hg⟩

theorem exists_real_weak_coordinate_iff (j : Fin d) (f : L2Class d E) :
    (∃ g : L2Class d E, HasWeakDeriv volume ⊤ [axis j] f g) ↔
      MemLp (fun ξ ↦ ξ j • (𝓕 (embedL2 f) : L2Class d (Complexified E)) ξ) 2 :=
  (exists_weakDeriv_embedL2_iff _ _).trans (exists_weak_coordinate_iff _ _)

theorem real_weak_coordinate_fourier (j : Fin d) (f g : L2Class d E) :
    HasWeakDeriv volume ⊤ [axis j] f g ↔
      (𝓕 (embedL2 g) : L2Class d (Complexified E)) =ᵐ[volume]
        (fun ξ ↦ (2 * π * Complex.I) •
          (ξ j • (𝓕 (embedL2 f) : L2Class d (Complexified E)) ξ)) :=
  (weakDeriv_embedL2_iff _ _ _).symm.trans (weak_coordinate_fourier _ _ _)

theorem real_weakPartial_fourier (α : MultiIndex d) (f g : L2Class d E) :
    HasWeakPartial ⊤ α f g ↔
      (𝓕 (embedL2 g) : L2Class d (Complexified E)) =ᵐ[volume]
        (fun ξ ↦ multiSymbol α ξ • (𝓕 (embedL2 f) : L2Class d (Complexified E)) ξ) :=
  (weakDeriv_embedL2_iff (coordinateDirections α) f g).symm.trans
    (weakPartial_fourier _ _ _)

theorem real_hasL2Partials_iff (m : ℕ) (f : L2Class d E) :
    HasL2Partials m f ↔ MemLp (weightedTransform m (embedL2 f)) 2 := by
  rw [← hasL2Partials_iff]
  exact forall_congr' fun α ↦ forall_congr' fun _ ↦
    exists_weakDeriv_embedL2_iff (coordinateDirections α) f

theorem real_weighted_norm_sq {f : L2Class d E} {g : MultiIndex d → L2Class d E}
    (hg : ∀ α ∈ indices d m, HasWeakPartial ⊤ α f (g α))
    (hf : MemLp (weightedTransform m (embedL2 f)) 2) :
    ‖hf.toLp _‖ ^ 2 = ∑ α ∈ indices d m, (coefficient m α : ℝ) * ‖g α‖ ^ 2 := by
  have h : ∀ α ∈ indices d m, HasWeakPartial ⊤ α (embedL2 f) (embedL2 (g α)) :=
    fun α ha ↦ (weakDeriv_embedL2_iff _ _ _).mpr (hg α ha)
  simpa only [norm_embedL2] using weighted_norm_sq (g := fun α ↦ embedL2 (g α)) h hf

theorem real_weighted_norm_bounds {f : L2Class d E} {g : MultiIndex d → L2Class d E}
    (hg : ∀ α ∈ indices d m, HasWeakPartial ⊤ α f (g α))
    (hf : MemLp (weightedTransform m (embedL2 f)) 2) :
    (∑ α ∈ indices d m, ‖g α‖ ^ 2) ≤ ‖hf.toLp _‖ ^ 2 ∧
    ‖hf.toLp _‖ ^ 2 ≤ ((d : ℝ) + 1) ^ m * ∑ α ∈ indices d m, ‖g α‖ ^ 2 := by
  rw [real_weighted_norm_sq hg hf]
  exact sum_norm_bounds _ _

namespace Hs
theorem embedL2_realPhysical {s : ℝ} (hs : 0 ≤ s) (f : realSpace s d E) :
    embedL2 (realPhysical hs f) = physical hs f.val :=
  Lp.ext ((embedL2_ae _).trans (realPhysical_embed hs f))

theorem mem_real_integer_iff (m : ℕ) (g : L2Class d E) :
    g ∈ Set.range (realPhysical (d := d) (E := E) (Nat.cast_nonneg m)) ↔ HasL2Partials m g := by
  rw [real_hasL2Partials_iff, ← hasL2Partials_iff, ← mem_integer_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, (embedL2_realPhysical _ _).symm⟩
  · rintro ⟨u, hu⟩
    have hr : u ∈ realSpace m d E := by
      apply (mem_realSpace_iff_physical (Nat.cast_nonneg m) u).mpr
      rw [hu]
      filter_upwards [embedL2_ae g] with x hx using ⟨g x, hx.symm⟩
    exact ⟨⟨u, hr⟩, embedL2_injective ((embedL2_realPhysical _ ⟨u, hr⟩).trans hu)⟩

end Hs
end Curvature.Sobolev
