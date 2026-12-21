import Curvature.Atoms.Setting.Slab
import Curvature.Cartan.MixedNorms.Measurable

/-!
# Measures and compact regional integrals on a framed slab

Definition 105.2 (`st:bobo6:setting`), parts (F), (Q) and (H0).
Mixed sizes evaluate the inner norm first. The slice family is extended
by zero to real time. At each included cap the smooth test itself is
used. No support condition is imposed on the Borel region.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.FramedSlab
open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "r3" => (EuclideanSpace.basisFun (Fin 3) ℝ)
local notation "r4" => (EuclideanSpace.basisFun (Fin 4) ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (h : FramedSlab g J t a b o)

local instance countable (s : J) : SecondCountableTopology (Leaf J t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- Spacetime volume and the measure obtained by dropping the lapse. -/
theorem measures :
    h.slab.spaceVolume = (h.slab.slab.joint r3).withDensity
      (fun p => ENNReal.ofReal (lapse A g t p)) ∧
    IsLocallyFiniteMeasure h.slab.spaceVolume ∧ SigmaFinite h.slab.spaceVolume ∧
    IsLocallyFiniteMeasure (h.slab.slab.joint r3) ∧ SigmaFinite (h.slab.slab.joint r3) ∧
    ∀ K, IsCompact K → h.slab.spaceVolume K < ⊤ ∧ h.slab.slab.joint r3 K < ⊤ := by
  obtain ⟨hl, hk, hs⟩ := h.slab.slab.dV_properties r4
  obtain ⟨hl', hk', hs'⟩ := h.slab.slab.joint_properties r3
  exact ⟨h.slab.slab.dV_eq_withDensity r4 r3, hl, hs, hl', hs',
    fun K hK => ⟨hk K hK, hk' K hK⟩⟩

theorem level_null (s : ℝ) :
    h.slab.spaceVolume {p | t p = s} = 0 ∧ h.slab.slab.joint r3 {p | t p = s} = 0 := by
  have hm : MeasurableSet {p | t p = s} := h.slab.clock_smooth.continuous.measurable
    (measurableSet_singleton s)
  have he : h.slab.slab.joint r3 {p | t p = s} = 0 := by
    rw [h.slab.slab.joint_apply r3 hm]
    refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
    have hs : ∀ᵐ v : ℝ, v ≠ s := by simp [ae_iff]
    filter_upwards [ae_restrict_mem J.connected.measurableSet,
      ae_restrict_of_ae hs] with v hv hne
    let r : J := ⟨v,hv⟩
    rw [h.slab.slab.slice_apply r3 r hm]
    have hz : inclusion J t r ⁻¹' {p | t p = s} = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun p hp => hne (p.property.symm.trans hp)
    rw [hz,measure_empty]
  exact ⟨(h.slab.slab.null_iff r4 r3 _).mpr he, he⟩

def mixedOn (D : Set ℝ) (p q : ℝ≥0∞) (u : M → ℝ≥0∞) :=
  eLpNorm (fun s => eLpNorm u q (h.slab.slab.slice r3 s)) p (volume.restrict D)

def mixed (p q : ℝ≥0∞) (u : M → ℝ≥0∞) := h.mixedOn J.carrier p q u

theorem inner_norm {u : M → ℝ≥0∞} (hu : Measurable u) (q : ℝ≥0∞) :
    Measurable (fun s => eLpNorm u q (h.slab.slab.slice r3 s)) ∧
    ∀ s : J, eLpNorm u q (h.slab.slab.slice r3 s.val) =
      eLpNorm (u ∘ inclusion J t s) q (h.slab.volume s) := by
  refine ⟨Cartan.Mixed.measurable_lp (h.slab.slab.measurable_slice r3) hu q, fun s => ?_⟩
  rw [h.slab.slab.slice_eq r3 s]
  exact eLpNorm_map_measure hu.aestronglyMeasurable measurable_subtype_coe.aemeasurable

def energy (f : M → ℝ) (s : J) : ℝ≥0∞ :=
  (1/2) * ∫⁻ x, ENNReal.ofReal (h.setting.T f x.val ^ 2 +
    arraySq (h.setting.d f x.val)) ∂h.slab.volume s

def capIntegrand (f : M → ℝ) (x : M) :=
  stress (g := g) f x (h.setting.e 0 x) (h.setting.e 0 x)

def cap (D : Set M) (f : M → ℝ) (s : J) : ℝ :=
  ∫ x in inclusion J t s ⁻¹' D, h.capIntegrand f x.val ∂h.slab.volume s

def source (D : Set M) (f : M → ℝ) : ℝ := ∫ x in D, bulk h.setting f x ∂h.slab.spaceVolume

theorem energy_eq (f : M → ℝ) (s : J) :
    h.energy f s = ∫⁻ x, ENNReal.ofReal (h.capIntegrand f x.val) ∂h.slab.volume s := by
  simp only [energy, capIntegrand, stress_time, ENNReal.ofReal_mul (show 0 ≤ (1/2 : ℝ) by norm_num)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_div_of_pos two_pos]
  norm_num

variable [T2Space M]

theorem integrable {f : M → ℝ} (hf : Test A f) (s : J) (D : Set M) :
    IntegrableOn (bulk h.setting f) D h.slab.spaceVolume ∧
    IntegrableOn (h.capIntegrand f ∘ inclusion J t s) (inclusion J t s ⁻¹' D)
      (h.slab.volume s) := by
  letI : IsLocallyFiniteMeasure h.slab.spaceVolume := h.measures.2.1
  letI : IsLocallyFiniteMeasure (h.slab.volume s) := (h.slab.slab.sliceVolume_properties r3 s).1
  obtain ⟨hk,hb⟩ := regional_support h.setting hf
  have h₁ := (smooth_bulk h.setting hf.smooth).mdifferentiable.continuous
  have h₂ : Continuous (h.capIntegrand f) :=
    (smooth_stress h.setting hf.smooth 0 0).mdifferentiable.continuous
  refine ⟨(h₁.integrable_of_hasCompactSupport hb).integrableOn, Integrable.integrableOn ?_⟩
  apply (h₂.comp continuous_subtype_val).integrable_of_hasCompactSupport
  have hc : IsClosed {p | t p = s.val} := isClosed_eq h.slab.clock_smooth.continuous continuous_const
  refine HasCompactSupport.of_support_subset_isCompact
    (hc.isClosedEmbedding_subtypeVal.isCompact_preimage hk) ?_
  exact fun _ hx => subset_closure hx

end Curvature.Atoms.FramedSlab
