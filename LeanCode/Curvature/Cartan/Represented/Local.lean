import Curvature.Cartan.Represented.Atom
import Curvature.Geometry.NormalLapse.Spacetime

/-!
# Compact-region L² estimate for the differentiated atom

Part 18, Definition 122.11 (`st:cartan-wave:represented`). A single set
of initial labels covers all the time sections of the compact region.
Its fixed measure comes from maximality in the given normal product.
-/

open Filter MeasureTheory Set Module TopologicalSpace IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Cartan
open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "b₃" => (EuclideanSpace.basisFun (Fin 3) ℝ)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M]
    {h : ReferenceSlab C J a b Φ} {C₀ : ℝ} {ν : Measure Γ} (P : PhaseFamily h C₀ ν)
    [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)

local instance countable (s : J) : SecondCountableTopology (Leaf J t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

namespace ReferenceSlab

def labels (_h : ReferenceSlab C J a b Φ) (D : Set M) : Set (Leaf J t a) :=
  Prod.snd '' ((fun z : J × Leaf J t a => Φ (z.1,z.2)) ⁻¹' D)

variable (h) {D : Set M}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M] in
theorem labels_compact (hD : IsCompact D) : IsCompact (h.labels D) := by
  apply IsCompact.image _ continuous_snd
  rw [h.product.embedding.isCompact_iff,image_preimage_eq_of_subset
    (by rw [h.product.onto.range_eq]; exact subset_univ _)]
  exact hD

def labelMeasure := h.product.measure b₃ a

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
theorem labels_finite (hD : IsCompact D) : h.labelMeasure (h.labels D) < ⊤ :=
  ((h.product.slice_metric a.property).toSmoothMetric.volumeMeasure_properties b₃).2.1 _
    (h.labels_compact hD)

end ReferenceSlab

namespace PhaseFamily

def factor (D : Set M) := (ENNReal.ofReal C₀ * h.labelMeasure (h.labels D)) ^ (1 / 2 : ℝ)

variable {D : Set M}

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
theorem factor_finite (hD : IsCompact D) : factor (h := h) (C₀ := C₀) D < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.labels_finite hD)).ne

theorem atom_square (hD : IsCompact D) (γ : Γ) (w : Sphere) (i : Fin 4)
    {q : ℝ → ℂ} (hq : Measurable q) :
    (∫⁻ p in D, ‖P.atom γ w i q p‖ₑ ^ 2 ∂h.spacetime e) ≤
      ENNReal.ofReal C₀ * h.labelMeasure (h.labels D) * ∫⁻ v, ‖q v‖ₑ ^ 2 := by
  let ρ := h.labelMeasure
  letI : SigmaFinite ρ :=
    ((h.product.slice_metric a.property).toSmoothMetric.volumeMeasure_properties b₃).2.2
  let F := D.indicator fun p => ‖P.atom γ w i q p‖ₑ ^ 2
  have hf : Measurable F := ((P.atom_measurable γ w i hq).enorm.pow_const _).indicator hD.measurableSet
  let G := fun p => F p * ENNReal.ofReal (lapse I g t p)
  have hg : Measurable G := hf.mul h.slab.lapse_continuous.measurable.ennreal_ofReal
  let L := ∫⁻ v, ‖q v‖ₑ ^ 2
  let A := fun s x => G (Φ (s,x))
  have hm : AEMeasurable (Function.uncurry A) ((volume.restrict J.carrier).prod ρ) :=
    hg.comp_aemeasurable (h.product.map_ae ρ)
  have he : (∫⁻ p in D, ‖P.atom γ w i q p‖ₑ ^ 2 ∂h.spacetime e) =
      ∫⁻ x, ∫⁻ s in J.carrier, A s x ∂volume ∂ρ := by
    rw [← lintegral_indicator hD.measurableSet]
    exact (h.product.spacetime_integral e b₃ h.product_maximal a hf).trans
      (lintegral_lintegral_swap (ν := ρ) (μ := volume.restrict J.carrier) (f := A) hm)
  rw [he]
  calc
    _ ≤ ∫⁻ x, (h.labels D).indicator (fun _ => ENNReal.ofReal C₀ * L) x ∂ρ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ h.labels D
      · rw [indicator_of_mem hx]
        exact le_trans (lintegral_mono fun s => mul_le_mul_left
          (indicator_le_self' (fun _ _ => zero_le) _) _) (P.atom_line γ w i x q)
      · rw [indicator_of_notMem hx]
        apply le_of_eq
        refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
        filter_upwards [ae_restrict_mem J.connected.measurableSet] with s hs
        have hn : Φ (s,x) ∉ D := fun hmem => hx ⟨(⟨s,hs⟩,x),hmem,rfl⟩
        simp [A,G,F,hn]
    _ = _ := by
      rw [lintegral_indicator_const (h.labels_compact hD).measurableSet]
      exact mul_right_comm _ _ _

theorem atom_bound (hD : IsCompact D) (γ : Γ) (w : Sphere) (i : Fin 4)
    {q : ℝ → ℂ} (hq : Measurable q) :
    eLpNorm (P.atom γ w i q) 2 ((h.spacetime e).restrict D) ≤
      factor (h := h) (C₀ := C₀) D * eLpNorm q 2 volume := by
  have H := ENNReal.rpow_le_rpow (P.atom_square e hD γ w i hq)
    (show (0:ℝ) ≤ 1 / 2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at H
  simpa only [factor,eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, ENNReal.rpow_two] using H

end PhaseFamily
end Curvature.Cartan
