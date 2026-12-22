import Curvature.Sharp.Frame.Density

/-!
# Signed pointwise and essential suprema

First assertions of `st:fm114-1:ray-representatives`. Signed real
functions are embedded in the extended reals, including for the
spatial supremum which may be infinite. A continuous positive weight
preserves the full support of Euclidean volume.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.RayRepresentatives

variable {s : ℝ} {m : ℕ}

theorem time_dense {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 s))
    {D : Set ℝ} (hD : D ⊆ Icc 0 s) (hd : Icc 0 s ⊆ closure D) :
    (⨆ t ∈ Icc 0 s, (u t : EReal)) = ⨆ t ∈ D, (u t : EReal) := by
  let a := ⨆ t ∈ D, (u t : EReal)
  have hc := continuous_coe_real_ereal.comp_continuousOn hu
  have he : EqOn (fun t => (u t : EReal)) (fun t => min (u t : EReal) a) D := by
    intro t ht
    change (u t : EReal) = min (u t : EReal) a
    apply Eq.symm
    apply min_eq_left
    unfold a
    exact le_iSup₂_of_le t ht le_rfl
  have hh := he.of_subset_closure hc (hc.inf continuousOn_const) hD hd
  exact le_antisymm (iSup₂_le fun _ ht => min_eq_left_iff.mp (hh ht).symm)
    (iSup₂_le fun t ht => le_iSup₂_of_le t (hD ht) le_rfl)

theorem time_essential (hs : 0 < s) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 s)) :
    (⨆ t ∈ Icc 0 s, (u t : EReal)) =
      essSup (fun t => (u t : EReal)) (volume.restrict (Icc 0 s)) := by
  let f := fun t => (u t : EReal)
  let μ := volume.restrict (Icc 0 s)
  have hc : ContinuousOn f (Icc 0 s) := continuous_coe_real_ereal.comp_continuousOn hu
  have he : f =ᵐ[μ] fun t => min (f t) (essSup f μ) :=
    (ae_le_essSup (μ := μ) (f := f)).mono fun _ h => (min_eq_left h).symm
  have hh := Measure.eqOn_Icc_of_ae_eq volume hs.ne he hc (hc.inf continuousOn_const)
  refine le_antisymm (iSup₂_le fun _ ht => min_eq_left_iff.mp (hh ht).symm)
    (essSup_le_of_ae_le _ ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using le_iSup₂_of_le t ht le_rfl

theorem countable_sup {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {u : ι → X → ℝ} (hu : ∀ i, Measurable (u i)) :
    Measurable (fun x => ⨆ i, (u i x : EReal)) :=
  Measurable.iSup fun i => measurable_coe_real_ereal.comp (hu i)

local notation "V" => EuclideanSpace ℝ (Fin m)

theorem space_essential {u : V → ℝ} (hu : Continuous u) :
    (⨆ x, (u x : EReal)) = essSup (fun x => (u x : EReal)) volume :=
  iSup_eq_essSup fun x _ hx =>
    (isOpen_lt continuous_const (continuous_coe_real_ereal.comp hu)).measure_ne_zero _ ⟨x,hx⟩

theorem density_essential {u ρ : V → ℝ} (hu : Continuous u)
    (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x) :
    (⨆ x, (u x : EReal)) = essSup (fun x => (u x : EReal))
      (volume.withDensity fun x => ENNReal.ofReal (ρ x)) := by
  have hac : volume ≪ volume.withDensity (fun x => ENNReal.ofReal (ρ x)) :=
    withDensity_absolutelyContinuous' hρ.measurable.ennreal_ofReal.aemeasurable
      (.of_forall fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  exact iSup_eq_essSup fun x _ hx h =>
    (isOpen_lt continuous_const (continuous_coe_real_ereal.comp hu)).measure_ne_zero _
      ⟨x,hx⟩ (hac h)

theorem length_essential {u : V → ℝ} (hu : Continuous u) :
    (⨆ x, ‖u x‖ₑ) = eLpNorm u ∞ volume := by
  rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  exact iSup_eq_essSup fun x _ hx => (isOpen_lt continuous_const hu.enorm).measure_ne_zero _ ⟨x,hx⟩

theorem time_length (hs : 0 < s) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 s)) :
    (⨆ t ∈ Icc 0 s, ‖u t‖ₑ) = eLpNorm u ∞ (volume.restrict (Icc 0 s)) := by
  rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  exact (Sharp.Frame.time_essSup hs hu.enorm).symm

end Curvature.Optical.RayRepresentatives
