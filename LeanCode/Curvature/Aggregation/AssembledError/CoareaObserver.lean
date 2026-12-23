import Curvature.Aggregation.AssembledError.Coarea
import Curvature.Aggregation.TensorCoarea.Observer

/-!
# Angular coarea without a lower bound for the null lapse, for observer tensors

Lemma `st:active-error:assembled:coarea` on an optical slab, for the amplitudes which are covariant
complex spacetime tensors of rank `r` with the observer length `size`. The components in an
orthonormal observer frame reduce it to the fixed fibre. The own norm `tensorOwn` is the supremum
over the angles and the levels of the norms in `L²(dt dA_t)` on the faces.
-/

open Bundle Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.AssembledError

open Angular (Space Sphere ChartPlane σ)
open Optical.AngularGeometry
open Optical.PhaseSlab (space size size_nonneg size_smul flatVolume face face_ae)
open Spectral (integrand synthesis synthesis_congr synthesis_map field BorelTensors BorelTensor)
open TensorCoarea
open TransportCap (SliceFrame exists_frame)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {D : NormalSlab J E M} {r : ℕ}

/-- The observer length of a real multiple. -/
theorem size_ofReal (p : ℝ × M) (c : ℝ) (F : (ℝ × E) [×r]→L[ℝ] ℂ) :
    size D p ((c : ℂ) • F) = |c| * size D p F := by
  have h : (c : ℂ) • F = c • F := ContinuousMultilinearMap.ext fun v => by
    change (c : ℂ) * F v = c • F v
    rw [Complex.real_smul]
  rw [h]
  exact size_smul D c F

variable [MeasurableSpace M] [MeasurableSpace E]
    {a : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℂ} {h : Space → ℂ}

omit [MeasurableSpace E] in
/-- Borel tensor amplitudes may be multiplied by Borel functions which are bounded in the angle. -/
theorem tensor_mul (ha : TensorSection D univ a) {c : ℝ × M → Sphere → ℝ}
    (hc : Measurable fun z : ↥(space J M) × Sphere => c z.1 z.2)
    (hb : ∀ p : ↥(space J M), ∃ C, ∀ θ, |c p θ| ≤ C) :
    TensorSection D univ fun p θ => (c p θ : ℂ) • a p θ where
  borel χ hχ v := by
    have h₁ : Measurable fun z : ↥(J.carrier ×ˢ χ.source) × ↥(univ : Set Sphere) =>
        ((⟨z.1.1,z.1.2.1,mem_univ _⟩,z.2.1) : ↥(space J M) × Sphere) :=
      (measurable_subtype_coe.comp measurable_fst).subtype_mk.prodMk
        (measurable_subtype_coe.comp measurable_snd)
    exact (Complex.measurable_ofReal.comp (hc.comp h₁)).mul (ha.borel χ hχ v)
  bounded t ht x := by
    obtain ⟨C,hC⟩ := hb ⟨(t,x),ht,mem_univ _⟩
    obtain ⟨A,hA⟩ := ha.bounded t ht x
    refine ⟨C * A,fun θ hθ => ?_⟩
    rw [size_ofReal]
    exact mul_le_mul (hC θ) (hA θ hθ) (size_nonneg D _) ((abs_nonneg _).trans (hC θ))

variable [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [BorelSpace E]
    (P : PositivePhase D ChartPlane (univ : Set Sphere))

/-- The own norm of a tensor amplitude, `sup_{ω,v} ‖a_ω‖_{L²(dt dA_t)}` on the faces. -/
def tensorOwn (a : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℂ) : ℝ≥0∞ :=
  ⨆ θ : Sphere, ⨆ v : ℝ, eLpNorm (fun p => size D p (a p θ)) 2 (face P v θ)

theorem tensorOwn_le {G : ℝ≥0∞}
    (hG : ∀ θ v, eLpNorm (fun p => size D p (a p θ)) 2 (face P v θ) ≤ G) : tensorOwn P a ≤ G :=
  iSup_le fun θ => iSup_le fun v => hG θ v

theorem tensorOwn_frame (ha : TensorSection D univ a) (e : SliceFrame D) :
    (ofPhase P).faceNorm univ (fun p θ => ‖frameMap e p (a p θ)‖ₑ) = tensorOwn P a := by
  rw [ofPhase_faceNorm P ((ha.fixed e).length_borel (ofPhase P) .univ),tensorOwn,iSup_comm]
  refine iSup_congr fun θ => iSup_congr fun v => ?_
  rw [iSup_pos (mem_univ θ)]
  refine eLpNorm_congr_enorm_ae ?_
  filter_upwards [face_ae P (mem_univ θ) v] with p hp
  rw [enorm_eq_self,← enorm_norm,frameMap_norm e hp.1]

/-- The norm of the output is the norm of its components. -/
theorem norm_frame (ha : TensorSection D univ a) (e : SliceFrame D) (h₁ : Integrable h volume)
    (h₂ : MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume) :
    eLpNorm (fun p => size D p (field P a h p)) 2 (flatVolume D) = eLpNorm (fun p =>
      synthesis ((ofPhase P).phase p) (fun θ => frameMap e p (a p θ)) h) 2
        (ofPhase P).flatVolume := by
  obtain ⟨g,d,he,-⟩ := exists_moment h₁ h₂
  rw [← ofPhase_flat P]
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [(ofPhase P).flat_ae] with p hp
  have h₃ : field P a h p = field P a g p := synthesis_congr _ _ he
  rw [synthesis_congr _ _ he,h₃,← ha.frame_field P e .univ d hp.1 p.2,frameMap_norm e hp.1]
  exact Real.norm_of_nonneg (size_nonneg D _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem observer_power_borel (l : ℤ) (m : ℕ) : Measurable fun z : ↥(space J M) × Sphere =>
    P.b z.1 z.2 ^ l * (P.b z.1 z.2 - 1) ^ m := by
  refine (congrArg Measurable (funext fun z => ?_)).mp (lapse_power_borel (ofPhase P) l m)
  rw [show (ofPhase P).b z.1 z.2 = P.b z.1 z.2 from ofPhase_b P z.1.2.1 z.1.1.2]

/-- Lemma `st:active-error:assembled:coarea` for covariant complex tensors on an optical slab. -/
theorem observer_lapse_coarea (ha : TensorSection D univ a) {B : ℝ}
    (hB : ∀ t ∈ J.carrier, ∀ x θ, P.b (t,x) θ ≤ B) (h₁ : Integrable h volume)
    (h₂ : MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume) :
    (∀ t ∈ J.carrier, ∀ x,
      Integrable (integrand (fun θ => P.u (t,x,θ)) (a (t,x)) h) volume) ∧
    BorelTensor J (field P a h) ∧
    eLpNorm (fun p => size D p (field P a h p)) 2 (flatVolume D) ≤
      ENNReal.ofReal (2*π*√(2*B)) * tensorOwn P a * moment h ∧
    ∀ κ H : ℝ, κ ∈ Ioo 0 1 → (∀ t ∈ J.carrier, ∀ x θ, |P.b (t,x) θ - 1| ≤ κ) →
      tensorOwn P a ≠ ⊤ → 0 ≤ H →
      (∀ m : ℕ, eLpNorm (fun p => size D p (field P
        (fun q θ => (((P.b q θ - 1) ^ m : ℝ) : ℂ) • a q θ) h p)) 2 (flatVolume D) ≤
          ENNReal.ofReal (H * κ ^ m)) →
      ∀ m : ℕ, ∀ l ∈ ({-1,0,1} : Set ℤ), eLpNorm (fun p => size D p (field P
        (fun q θ => ((P.b q θ ^ l * (P.b q θ - 1) ^ m : ℝ) : ℂ) • a q θ) h p)) 2
          (flatVolume D) ≤ ENNReal.ofReal ((1-κ)⁻¹ * (H * κ ^ m)) := by
  obtain ⟨e⟩ := exists_frame D
  obtain ⟨g,d,he,-⟩ := exists_moment h₁ h₂
  have hB' : ∀ t ∈ J.carrier, ∀ x θ, (ofPhase P).b (t,x) θ ≤ B :=
    fun t ht x θ => (ofPhase_b P ht x).trans_le (hB t ht x θ)
  obtain ⟨-,-,h₃,h₄⟩ := fixed_lapse_coarea (ofPhase P) (ha.fixed e) hB' h₁ h₂
  rw [tensorOwn_frame P ha e] at h₃ h₄
  refine ⟨fun t ht x => (ha.integrable P .univ d ht x).congr (integrand_class _ _ he).symm,?_,
    (norm_frame P ha e h₁ h₂).trans_le h₃,fun κ H hκ hβ hf hH h₀ m l hl => ?_⟩
  · have h₅ : field P a h = field P a g := funext fun p => synthesis_congr _ _ he
    rw [h₅]
    exact ha.field_borel P .univ d
  · have hβ' : ∀ t ∈ J.carrier, ∀ x θ, |(ofPhase P).b (t,x) θ - 1| ≤ κ := fun t ht x θ => by
      rw [ofPhase_b P ht x]
      exact hβ t ht x θ
    have h₅ (l : ℤ) (m : ℕ) : eLpNorm (fun p => size D p (field P
        (fun q θ => ((P.b q θ ^ l * (P.b q θ - 1) ^ m : ℝ) : ℂ) • a q θ) h p)) 2
          (flatVolume D) = eLpNorm (fun p => synthesis ((ofPhase P).phase p) (fun θ =>
            (((ofPhase P).b p θ ^ l * ((ofPhase P).b p θ - 1) ^ m : ℝ) : ℂ) •
              frameMap e p (a p θ)) h) 2 (ofPhase P).flatVolume := by
      have h₆ := tensor_mul ha (c := fun p θ => P.b p θ ^ l * (P.b p θ - 1) ^ m)
        (observer_power_borel P l m) fun p => by
          obtain ⟨C,hC⟩ := lapse_power_bounded hκ.2 l m
          exact ⟨C,fun θ => hC _ (hβ p.1.1 p.2.1 p.1.2 θ)⟩
      rw [norm_frame P h₆ e h₁ h₂]
      refine eLpNorm_congr_ae ?_
      filter_upwards [(ofPhase P).flat_ae] with p hp
      refine congrArg (fun A => synthesis ((ofPhase P).phase p) A h) (funext fun θ => ?_)
      rw [map_smul,show (ofPhase P).b p θ = P.b p θ from ofPhase_b P hp.1 p.2]
    rw [h₅]
    refine h₄ κ H hκ hβ' hf hH (fun m => ?_) m l hl
    have h₆ := h₅ 0 m
    simp only [zpow_zero,one_mul] at h₆
    exact h₆.symm.trans_le (h₀ m)

end Curvature.Aggregation.AssembledError
