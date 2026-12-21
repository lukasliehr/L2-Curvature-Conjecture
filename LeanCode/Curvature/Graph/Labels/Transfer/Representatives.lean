import Curvature.Graph.Labels.Transfer.Selection

/-!
# Scalar representatives in the working labels

A finite family of overlap identities holds simultaneously almost
everywhere in each chart. Chart volume equivalence also transports
null changes in the opposite direction, from a working patch to
the manifold.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Labels

open Harmonic (X volumeMeasure)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData chart_ae)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)

variable (rank : Index S ↪ ℕ) {q u : Index S → X → ℝ}

def Compatible (q : Index S → X → ℝ) : Prop :=
  ∀ i j, ∀ᵐ x ∂(patch S i).μ, (label S i).symm x ∈ available S j →
    q i x = q j (label S j ((label S i).symm x))

theorem transfer_agrees (h : Compatible S q) (i : Index S) :
    transfer S rank q ∘ (label S i).symm =ᵐ[(patch S i).μ] q i := by
  filter_upwards [ae_all_iff.mpr (h i)] with x hx
  exact (hx _ (first_mem S rank ((label S i).symm x))).symm

theorem transfer_sum (q : Index S → X → ℝ) :
    transfer S rank q = ∑ i, (piece S rank i).indicator (q i ∘ label S i) := by
  classical
  funext y
  rw [Finset.sum_apply,Finset.sum_eq_single (first S rank y)]
  · exact (indicator_of_mem (show y ∈ piece S rank (first S rank y) from rfl) _).symm
  · intro j _ hj
    exact indicator_of_notMem (show y ∉ piece S rank j from fun he => hj he.symm) _
  · simp

section
variable [MeasurableSpace Y] [BorelSpace Y]

theorem transfer_borel (hm : ∀ i, Measurable (q i)) : Measurable (transfer S rank q) := by
  rw [transfer_sum]
  rw [show (∑ i, (piece S rank i).indicator (q i ∘ label S i)) =
    fun y => ∑ i, (piece S rank i).indicator (q i ∘ label S i) y from
      funext fun y => Finset.sum_apply y _ _]
  refine Finset.measurable_sum _ fun i _ => ?_
  let t := piece S rank i
  let f := q i ∘ label S i
  apply measurable_of_restrict_of_restrict_compl (piece_measurable S rank i)
  · have he : t.restrict (t.indicator f) = t.restrict f :=
      funext fun y => indicator_of_mem y.property _
    rw [he]
    exact (hm i).comp ((label S i).continuousOn.mono
      ((piece_sub S rank i).trans inter_subset_left)).restrict.measurable
  · have he : tᶜ.restrict (t.indicator f) = fun _ => 0 :=
      funext fun y => indicator_of_notMem y.property _
    rw [he]
    exact measurable_const

end

variable [IsManifold I ∞ Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {g : BilinearField I Y} (hg : IsRiemannian I g)

theorem chart_to_labels (i : Index S) {P : X → Prop}
    (h : ∀ᵐ x ∂(patch S i).μ, P x) :
    ∀ᵐ y ∂volumeMeasure hg, y ∈ available S i → P (label S i y) := by
  have hc : ∀ᵐ y ∂(volumeMeasure hg).restrict (label S i).source,
      y ∈ available S i → P (label S i y) := by
    apply (chart_ae hg (label_atlas S i)).mpr
    have hh := (ae_restrict_iff' (working S i).isOpen.measurableSet).mp h
    filter_upwards [ae_restrict_of_ae hh,ae_restrict_mem (label S i).open_target.measurableSet]
      with x hx hx' hy
    rw [(label S i).right_inv hx']
    exact hx (by simpa only [mem_preimage,(label S i).right_inv hx'] using hy.2)
  filter_upwards [(ae_restrict_iff' (label S i).open_source.measurableSet).mp hc] with y hy h'
  exact hy h'.1 h'

theorem transfer_congr (he : ∀ i, q i =ᵐ[(patch S i).μ] u i) :
    transfer S rank q =ᵐ[volumeMeasure hg] transfer S rank u := by
  filter_upwards [ae_all_iff.mpr fun i => chart_to_labels S hg i (P := fun x => q i x = u i x)
    (he i)] with y hy
  exact hy _ (first_mem S rank y)

theorem transfer_version (hm : ∀ i, AEStronglyMeasurable (q i) (patch S i).μ) :
    ∃ v : Index S → X → ℝ, (∀ i, Measurable (v i)) ∧
      (∀ i, q i =ᵐ[(patch S i).μ] v i) ∧ Measurable (transfer S rank v) ∧
      transfer S rank q =ᵐ[volumeMeasure hg] transfer S rank v := by
  have hv (i) := (hm i).stronglyMeasurable_mk.measurable
  have he (i) := (hm i).ae_eq_mk
  exact ⟨_,hv,he,transfer_borel S rank hv,transfer_congr S rank hg he⟩

theorem transfer_measurable (hm : ∀ i, AEStronglyMeasurable (q i) (patch S i).μ) :
    AEStronglyMeasurable (transfer S rank q) (volumeMeasure hg) := by
  obtain ⟨_,_,_,hv,he⟩ := transfer_version S rank hg hm
  exact hv.aestronglyMeasurable.congr he.symm

end Curvature.Graph.Labels
