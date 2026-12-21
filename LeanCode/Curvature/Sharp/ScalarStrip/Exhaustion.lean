import Curvature.Sharp.ScalarStrip.Box

/-!
# Passing from finite boxes to unbounded strips

Every point is eventually in the boxes. The estimates pass to the
limit by Fatou for the extended sixth norm, so its finiteness is
a conclusion when the two second norms are finite.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Sharp.ScalarStrip
open Sobolev.Grid (Triple)

namespace Data

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set V} {e : Fin 3 → V}
    {h Z : V → ℝ} (H : Data S e h Z)
include H

theorem mono {U : Set V} (hu : U ⊆ S) : Data U e h Z := by
  refine ⟨H.continuous.mono hu,H.control.mono hu,fun x hx => H.nonneg x (hu hx),
    fun x hx => H.control_nonneg x (hu hx),fun i => ?_⟩
  obtain ⟨d,hc,hd⟩ := H.jet i
  exact ⟨d,hc.mono hu,fun x hx => hd x (interior_mono hu hx)⟩

theorem pullback (A : W ≃L[ℝ] V) {b : Fin 3 → W} (he : ∀ i, A (b i) = e i) :
    Data (A ⁻¹' S) b (h ∘ A) (Z ∘ A) := by
  refine ⟨H.continuous.comp A.continuous.continuousOn Subset.rfl,
    H.control.comp A.continuous.continuousOn Subset.rfl,
    fun x hx => H.nonneg _ hx,fun x hx => H.control_nonneg _ hx,fun i => ?_⟩
  obtain ⟨d,hc,hd⟩ := H.jet i
  refine ⟨d ∘ A,hc.comp A.continuous.continuousOn Subset.rfl,fun x hx => ?_⟩
  obtain ⟨⟨J,hJ,hval⟩,hb⟩ := hd (A x) (A.toHomeomorph.isOpenMap.interior_preimage_subset_preimage_interior hx)
  refine ⟨⟨_,hJ.comp x A.hasFDerivAt,?_⟩,hb⟩
  change J (A (b i)) = _
  rw [he,hval]
  rfl

end Data

variable {S : Set Triple} {h Z : Triple → ℝ} {a b : ℝ}

theorem exhaustion (hs : MeasurableSet S) (H : Data S basis h Z) (B : ℕ → Box)
    (hi : ∀ n, (B n).carrier ⊆ S)
    (he : ∀ x ∈ S, ∀ᶠ n in atTop, x ∈ (B n).carrier) :
    eLpNorm h 6 (volume.restrict S) ≤
      eLpNorm h 2 (volume.restrict S) + 4 * eLpNorm Z 2 (volume.restrict S) := by
  let f (n : ℕ) := (B n).carrier.indicator h
  have hm (n) : MeasurableSet (B n).carrier := (B n).compact.measurableSet
  have ht : ∀ᵐ x ∂volume.restrict S, Tendsto (fun n => f n x) atTop (𝓝 (h x)) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact tendsto_const_nhds.congr' ((he x hx).mono fun _ hn => (indicator_of_mem hn h).symm)
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := f) (.of_forall fun n => ?_)
    (fun n => (H.continuous.aestronglyMeasurable hs).indicator (hm n)) ht
  unfold f
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hm n),
    Measure.restrict_restrict_of_subset (hi n)]
  have hh := Measure.restrict_mono_set (volume : Measure Triple) (hi n)
  exact (Box.six (H.mono (hi n))).trans
    (add_le_add (eLpNorm_mono_measure _ hh) (mul_le_mul_right (eLpNorm_mono_measure _ hh) _))

private def radius (n : ℕ) := (n:ℝ)+1

private theorem radius_width (n : ℕ) : 1 ≤ radius n - -radius n := by
  unfold radius
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem radius_eventually (x : ℝ) :
    ∀ᶠ n in atTop, x ∈ Icc (-radius n) (radius n) := by
  have h : Tendsto radius atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop |x|)] with n hn
  exact abs_le.mp hn

theorem six_full (H : Data univ basis h Z) :
    eLpNorm h 6 volume ≤ eLpNorm h 2 volume + 4 * eLpNorm Z 2 volume := by
  let B (n) : Box := ⟨-radius n,radius n,-radius n,radius n,-radius n,radius n,
    radius_width n,radius_width n,radius_width n⟩
  have he (x : Triple) (_ : x ∈ (univ : Set Triple)) : ∀ᶠ n in atTop, x ∈ (B n).carrier := by
    filter_upwards [radius_eventually x.1,radius_eventually x.2.1,radius_eventually x.2.2]
      with n h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
  simpa only [Measure.restrict_univ] using exhaustion MeasurableSet.univ H B
    (fun _ => subset_univ _) he

theorem six_slab (hab : 1 ≤ b-a) (H : Data (Icc a b ×ˢ univ) basis h Z) :
    let μ := (volume.restrict (Icc a b)).prod ((volume : Measure ℝ).prod volume)
    eLpNorm h 6 μ ≤ eLpNorm h 2 μ + 4 * eLpNorm Z 2 μ := by
  let B (n) : Box := ⟨a,b,-radius n,radius n,-radius n,radius n,
    hab,radius_width n,radius_width n⟩
  have hi (n) : (B n).carrier ⊆ Icc a b ×ˢ univ := fun _ h => ⟨h.1,trivial⟩
  have he (x : Triple) (hx : x ∈ Icc a b ×ˢ univ) : ∀ᶠ n in atTop, x ∈ (B n).carrier := by
    filter_upwards [radius_eventually x.2.1,radius_eventually x.2.2]
      with n h₂ h₃ using ⟨hx.1,h₂,h₃⟩
  dsimp only
  rw [Measure.restrict_prod_eq_prod_univ]
  exact exhaustion (measurableSet_Icc.prod MeasurableSet.univ) H B hi he

end Curvature.Sharp.ScalarStrip
