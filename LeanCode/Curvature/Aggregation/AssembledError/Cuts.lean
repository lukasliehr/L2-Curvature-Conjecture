import Curvature.Aggregation.AssembledError.Covector

/-!
# The volume on the birth cuts

For `st:zp-s147:errors`. On a cut `[s,S]` the volume is `dV = n dt dμ_t`, restricted to the cut.
The singleton has volume zero, so both output norms vanish there. On `ℝ³` this volume has the
positive smooth density `n√det g_t` for `dt dx`, up to the caps. Hence `L²(dV)` convergence implies
convergence in `L²(dt dx)` on compact subsets of the slab.
-/

open Filter Manifold MeasureTheory Module Set IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (Space)
open Optical.AngularGeometry
open Optical.NormalData (Event)
open Optical.PhaseSlab (cap_null carrier_measurable density density_continuousOn flatVolume
  flatVolume_compl lintegral_slabVolume lintegral_sliceVolume slabVolume sliceVolume space)
open Optical.Slab (side)

section Cut

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace E]
    [BorelSpace E] (D : NormalSlab J E M) {s s' S : ℝ}

/-- The volume `dV = n dt dμ_t` on the cut `[s,S]`. -/
def cutVolume (s S : ℝ) : Measure (ℝ × M) := (slabVolume D).restrict (Icc s S ×ˢ univ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace E] [BorelSpace E] in
theorem cut_measurable (s S : ℝ) : MeasurableSet (Icc s S ×ˢ univ : Set (ℝ × M)) :=
  measurableSet_Icc.prod .univ

/-- The singleton has volume zero. -/
theorem cutVolume_singleton (s : ℝ) : cutVolume D s s = 0 := by
  rw [cutVolume,Icc_self]
  exact Measure.restrict_eq_zero.mpr (cap_null (D := D) s)

/-- Restriction to a later cut. -/
theorem cutVolume_restrict (h : s ≤ s') :
    (cutVolume D s S).restrict (Icc s' S ×ˢ univ) = cutVolume D s' S :=
  Measure.restrict_restrict_of_subset (prod_mono (Icc_subset_Icc_left h) subset_rfl)

theorem cutVolume_mono (h : s ≤ s') : cutVolume D s' S ≤ cutVolume D s S := by
  rw [← cutVolume_restrict D h]
  exact Measure.restrict_le_self

/-- The slab carries its volume. -/
theorem slabVolume_mem : ∀ᵐ p ∂slabVolume D, p.1 ∈ J.carrier := by
  have h : ∀ᵐ p ∂flatVolume D, p ∈ space J M := ae_iff.mpr (flatVolume_compl D)
  have h' : ∀ᵐ p ∂slabVolume D, p ∈ space J M :=
    (withDensity_absolutelyContinuous (flatVolume D) _).ae_le h
  exact h'.mono fun p hp => hp.1

theorem cutVolume_mem : ∀ᵐ p ∂cutVolume D s S, p.1 ∈ J.carrier :=
  ae_restrict_of_ae (slabVolume_mem D)

/-- On a slab over `[a,S]` the cut at `a` is everything. -/
theorem cutVolume_full (h : J.carrier ⊆ Icc s S) : cutVolume D s S = slabVolume D :=
  Measure.restrict_eq_self_of_ae_mem ((slabVolume_mem D).mono fun _ hp => ⟨h hp,mem_univ _⟩)

/-- The `L²(dV)` norm of a complex covector field on a cut, with the observer length. -/
def covectorNorm (s S : ℝ) (Z : ℝ × M → (ℝ × E) →L[ℝ] ℂ) : ℝ≥0∞ :=
  eLpNorm (fun p => covLength D p (Z p)) 2 (cutVolume D s S)

/-- The `L²(dV)` norm of a spatial covector field on a cut, with the length dual to `g_t`. -/
def spatialNorm (s S : ℝ) (ζ : ℝ × M → E →L[ℝ] ℂ) : ℝ≥0∞ :=
  eLpNorm (fun p => spatialLength D p (ζ p)) 2 (cutVolume D s S)

/-- Projection to the spatial differential does not increase the norm. -/
theorem spatialNorm_le (Z : ℝ × M → (ℝ × E) →L[ℝ] ℂ) :
    spatialNorm D s S (fun p => (Z p).comp (.inr ℝ ℝ E)) ≤ covectorNorm D s S Z := by
  refine eLpNorm_mono_ae ((cutVolume_mem D).mono fun p hp => ?_)
  have h₁ : 0 ≤ spatialLength D p ((Z p).comp (.inr ℝ ℝ E)) := covLength_nonneg D p _
  have h₂ : 0 ≤ covLength D p (Z p) := covLength_nonneg D p _
  exact (Real.norm_of_nonneg h₁).trans_le
    ((spatialLength_le hp (Z p)).trans_eq (Real.norm_of_nonneg h₂).symm)

theorem covectorNorm_congr {Z W : ℝ × M → (ℝ × E) →L[ℝ] ℂ} (h : Z =ᵐ[cutVolume D s S] W) :
    covectorNorm D s S Z = covectorNorm D s S W :=
  eLpNorm_congr_ae (h.mono fun p hp => congrArg (covLength D p) hp)

theorem covectorNorm_smul (a : ℂ) (Z : ℝ × M → (ℝ × E) →L[ℝ] ℂ) :
    covectorNorm D s S (fun p => a • Z p) = ‖a‖ₑ * covectorNorm D s S Z := by
  have h := eLpNorm_const_smul ‖a‖ (fun p => covLength D p (Z p)) 2 (cutVolume D s S)
  rw [enorm_norm] at h
  exact (eLpNorm_congr_ae ((cutVolume_mem D).mono fun p hp => covLength_smul hp a (Z p))).trans h

theorem covectorNorm_add {Z W : ℝ × M → (ℝ × E) →L[ℝ] ℂ}
    (hZ : AEStronglyMeasurable (fun p => covLength D p (Z p)) (cutVolume D s S))
    (hW : AEStronglyMeasurable (fun p => covLength D p (W p)) (cutVolume D s S)) :
    covectorNorm D s S (fun p => Z p + W p) ≤ covectorNorm D s S Z + covectorNorm D s S W := by
  have h : covectorNorm D s S (fun p => Z p + W p) ≤
      eLpNorm (fun p => covLength D p (Z p) + covLength D p (W p)) 2 (cutVolume D s S) := by
    refine eLpNorm_mono fun p => ?_
    rw [Real.norm_of_nonneg (covLength_nonneg D p _)]
    exact (covLength_add D p _ _).trans (le_abs_self _)
  exact h.trans (eLpNorm_add_le hZ hW one_le_two)

theorem covectorNorm_mono (h : s ≤ s') (Z : ℝ × M → (ℝ × E) →L[ℝ] ℂ) :
    covectorNorm D s' S Z ≤ covectorNorm D s S Z :=
  eLpNorm_mono_measure _ (cutVolume_mono D h)

end Cut

section Density

variable {J : Time.Domain} (D : NormalSlab J Space Space)

/-- The density `n√det g_t` of the volume. -/
def volumeDensity (p : Event) : ℝ := D.n p * density D (chartAt Space (0:Space)) p

variable {D} in
theorem volumeDensity_pos {p : Event} (hp : p.1 ∈ J.carrier) : 0 < volumeDensity D p := by
  refine mul_pos (D.positive p.1 hp p.2) (metricDensity_pos _ ?_)
  exact NormalSlab.spatialIn_invertible (D := D) ⟨hp,mem_univ _⟩ (chart_mem_maximalAtlas 0)

theorem volumeDensity_continuous : ContinuousOn (volumeDensity D) (side J.carrier Space) := by
  have hn : ContinuousOn D.n (side J.carrier Space) := fun p hp =>
    (D.lapse_smoothWithin hp.1).continuousWithinAt
  exact hn.mul ((density_continuousOn D (chart_mem_maximalAtlas (0:Space))).mono
    fun p hp => ⟨hp.1,mem_univ _⟩)

theorem side_measurable (J : Time.Domain) : MeasurableSet (side J.carrier Space) :=
  (carrier_measurable J).prod .univ

/-- The volume has the density `n√det g_t` for `dt dx` on the slab. -/
theorem slabVolume_density : slabVolume D = (volume.restrict (side J.carrier Space)).withDensity
    fun p => ENNReal.ofReal (volumeDensity D p) := by
  have hm : AEMeasurable (fun p => ENNReal.ofReal (volumeDensity D p))
      (volume.restrict (side J.carrier Space)) :=
    ((volumeDensity_continuous D).aemeasurable (side_measurable J)).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hr : (volume : Measure Event).restrict (side J.carrier Space) =
      (volume.restrict J.carrier).prod volume := by
    rw [side,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  rw [lintegral_slabVolume D hf,lintegral_withDensity_eq_lintegral_mul₀ hm hf.aemeasurable]
  have hm' := hm.mul (hf.aemeasurable (μ := volume.restrict (side J.carrier Space)))
  rw [hr] at hm' ⊢
  rw [lintegral_prod _ hm']
  refine setLIntegral_congr_fun (carrier_measurable J) fun t ht => ?_
  have hn : Measurable fun x : Space => ENNReal.ofReal (D.n (t,x)) := by
    have h : ContinuousOn D.n (side J.carrier Space) := fun p hp =>
      (D.lapse_smoothWithin hp.1).continuousWithinAt
    exact (h.comp_continuous (Continuous.prodMk_right t) fun x =>
      ⟨ht,mem_univ x⟩).measurable.ennreal_ofReal
  have hf' : Measurable fun x : Space => ENNReal.ofReal (D.n (t,x)) * f (t,x) :=
    hn.mul (hf.comp measurable_prodMk_left)
  rw [lintegral_sliceVolume D (chart_mem_maximalAtlas (0:Space)) ht hf' (subset_univ _)]
  refine (setLIntegral_congr (show (chartAt Space (0:Space)).target =ᵐ[volume] univ from
    .of_forall fun _ => rfl)).trans ?_
  rw [Measure.restrict_univ]
  refine lintegral_congr fun x => ?_
  change ENNReal.ofReal (D.n (t,x)) * f (t,x) * ENNReal.ofReal (density D _ (t,x)) =
    ENNReal.ofReal (D.n (t,x) * density D _ (t,x)) * f (t,x)
  rw [ENNReal.ofReal_mul (D.positive t ht x).le]
  ring

end Density
end Curvature.Aggregation.AssembledError
