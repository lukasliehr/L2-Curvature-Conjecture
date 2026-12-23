import Curvature.Aggregation.TensorCoarea.Phase
import Curvature.Optical.CapProducts.Norms

/-!
# Fixed-cap integrals and coarea losses

Lemma `st:fd136-4:coarea` for amplitudes with values in a fixed finite-dimensional fibre, for
instance scalars and the components of slice tensors in an orthonormal frame. The datum lies on the
annulus `Λ/2 ≤ |ξ| ≤ 2Λ` with directions in the cap of area `πδ²`, and `b ≤ 5/4`. The angular
coarea bound gives the constant `2π√(5/2)`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation.Spectral (annulus integrand synthesis Datum)
open Aggregation.TensorCoarea (Moment moment ofPhase LevelSlab norm_of_squares)
open Angular (Space Sphere σ)
open Buffer Buffer.FixedData
open Initial.Differentiate (unit)
open PhaseSlab (SpectralCap sliceVolume flatVolume slabVolume sectionArea face)

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η)

/-- The phase at a point as a function of the angle. -/
def angle (p : ℝ × Space) (θ : Sphere) : ℝ := D.u (p.1,p.2,θ)

theorem angle_measurable {p : ℝ × Space} (hp : p ∈ region S) : Measurable (angle D p) :=
  (PhaseSlab.phase_borel D.phase).of_uncurry_left
    (x := (⟨p,hp⟩ : ↥(PhaseSlab.space (Time.Domain.closedInterval D.pos) Space)))

section Datum

variable {g : D.Data} {f : Space → ℂ}

/-- A representative of the datum is a datum for the angular coarea bound, with directions in the
cap. -/
theorem moment_datum (H : D.spectral.Represents g f) :
    Moment D.cap f ∧ moment f ≤ ENNReal.ofReal (2*2^D.j) * ‖g‖ₑ := by
  have hd := (D.representative H).1
  have h1 : Datum (annulus (2^D.j)) f :=
    ⟨hd.borel,fun ξ hξ => hd.off ξ fun h => hξ (D.mem_sector.mp h).1,hd.square⟩
  refine ⟨Moment.of_annulus (pow_pos two_pos _) h1 fun ξ _ hu =>
    hd.off ξ fun h => hu (D.mem_sector.mp h).2,(Moment.moment_annulus h1).trans_eq ?_⟩
  rw [(D.representative H).2]

variable {V : Type*} [NormedAddCommGroup V] {G : ℝ × Space → Sphere → V}

/-- The amplitude at a point, extended by zero from the cap. -/
theorem amplitude_point (hG : D.Amplitude G) {p : ℝ × Space} (hp : p ∈ region S) :
    StronglyMeasurable (D.cap.indicator (G p)) := by
  have hc : MeasurableSet D.cap := D.spectral.cap_measurable
  have h1 : StronglyMeasurable fun θ : D.cap => G p θ :=
    hG.borel.comp_measurable (measurable_const.prodMk measurable_id : Measurable fun θ : D.cap =>
      ((⟨p,hp⟩ : ↥(region S)),θ))
  have h2 := (MeasurableEmbedding.subtype_coe hc).stronglyMeasurable_extend h1
    (stronglyMeasurable_zero (β := V))
  refine (congrArg StronglyMeasurable (funext fun θ => ?_)).mpr h2
  by_cases hθ : θ ∈ D.cap
  · rw [indicator_of_mem hθ]
    exact (Subtype.val_injective.extend_apply (fun θ : D.cap => G p θ) 0 ⟨θ,hθ⟩).symm
  · rw [indicator_of_notMem hθ]
    refine (Function.extend_apply' (fun θ : D.cap => G p θ) (fun _ => (0:V)) θ ?_).symm
    rintro ⟨x,rfl⟩
    exact hθ x.2

variable [NormedSpace ℂ V]

theorem op_integrable (hG : D.Amplitude G) (H : D.spectral.Represents g f) {p : ℝ × Space}
    (hp : p ∈ region S) : Integrable (integrand (angle D p) (G p) f) volume :=
  (moment_datum D H).1.integrable (angle_measurable D hp) (amplitude_point D hG hp)
    (hG.bounded p hp)

/-- The integral `A_G g` as a synthesis. -/
theorem op_synthesis [CompleteSpace V] (hG : D.Amplitude G) (H : D.spectral.Represents g f)
    {p : ℝ × Space} (hp : p ∈ region S) : D.op G g p = synthesis (angle D p) (G p) f := by
  have hs : MeasurableSet D.sector := D.spectral.spectrum_measurable
  rw [(D.op_eq hG H hp).2,synthesis,← integral_indicator hs]
  refine congrArg (fun F : Space → V => ∫ ξ, F ξ) (funext fun ξ => ?_)
  by_cases hξ : ξ ∈ D.sector
  · have h6 : ξ ≠ 0 := fun h => (Aggregation.Spectral.cap_support D.spectral).origin (h ▸ hξ)
    rw [indicator_of_mem hξ,Aggregation.Spectral.integrand_apply _ _ _ h6]
    rfl
  · rw [indicator_of_notMem hξ]
    by_cases h6 : ξ = 0
    · rw [h6,Aggregation.Spectral.integrand_origin]
    · rw [Aggregation.Spectral.integrand_apply _ _ _ h6,H.off ξ hξ,mul_zero,zero_smul]

/-- The integral is linear in the datum. -/
theorem op_linear [CompleteSpace V] (hG : D.Amplitude G) {p : ℝ × Space} (hp : p ∈ region S) (c : ℂ)
    (g g' : D.Data) : D.op G (c • g + g') p = c • D.op G g p + D.op G g' p := by
  have hc : MeasurableSet D.cap := D.spectral.cap_measurable
  obtain ⟨C,hC⟩ := hG.bounded p hp
  refine D.spectral.operator_linear (angle_measurable D hp) (M := C) ?_ hC c g g'
  refine (amplitude_point D hG hp).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hc] with θ hθ
  exact indicator_of_mem hθ _

end Datum

/-! ### The estimates -/

/-- The constant `C_co = 2π√(5/2)`. -/
def coareaConst : ℝ := 2*π*√(5/2)

theorem coareaConst_pos : 0 < coareaConst := by
  unfold coareaConst
  positivity

/-- The norm coefficient `2Λ(2π(5/4)πδ²)^{1/2} = C_co Λδ`. -/
theorem cap_constant : (σ D.cap * ENNReal.ofReal (2*π) * ENNReal.ofReal (5/4))^(1/2:ℝ) *
    ENNReal.ofReal (2*2^D.j) = ENNReal.ofReal (coareaConst * 2^D.j * D.δ) := by
  have hδ : 0 < D.δ := D.spectral.δ_mem.1
  have hΛ : (0:ℝ) < 2^D.j := pow_pos two_pos _
  rw [D.spectral.cap_area,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← Real.sqrt_eq_rpow]
  have h1 : π*D.spectral.δ^2*(2*π)*(5/4) = (π*D.δ)^2*(5/2) := by ring
  rw [h1,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),coareaConst]
  congr 1
  ring

/-- The null lapse is at most `5/4`. -/
theorem b_le {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) : D.b (t,x) θ ≤ 5/4 := by
  have h := abs_le.mp (D.b_near ht x θ)
  linarith [h.2]

variable {V : Type*} [NormedAddCommGroup V] {G : ℝ × Space → Sphere → V}

theorem amplitude_fixed [MeasurableSpace V] [BorelSpace V] (hG : D.Amplitude G) :
    LevelSlab.FixedSection (Icc 0 S) D.cap G where
  borel := hG.borel.measurable
  bounded t ht x := hG.bounded (t,x) ⟨ht,mem_univ x⟩

/-- The hypotheses of the angular coarea bound for the optical slab with `b ≤ 5/4`. -/
theorem lapse_factor : (∀ t ∈ Icc 0 S, ∀ x, (ofPhase D.phase).n (t,x) ∈ Ioc 0 1) ∧
    ∀ t ∈ Icc 0 S, ∀ x θ, (ofPhase D.phase).b (t,x) θ ≤ 5/4 :=
  ⟨fun t ht x => ⟨D.slab.positive t ht x,(D.lapse t ht x).2⟩,fun _ ht x θ =>
    (Aggregation.TensorCoarea.ofPhase_b D.phase ht x).trans_le (b_le D ht x θ)⟩

section Bounds

variable [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
    (hG : D.Amplitude G) (g : D.Data)
include hG

theorem op_measurable : Measurable fun p : ↥(region S) => D.op G g p := by
  letI := FiniteDimensional.complete ℂ V
  obtain ⟨f,H⟩ := D.spectral.exists_representative g
  have h1 := (amplitude_fixed D hG).synthesis_measurable (ofPhase D.phase)
    D.spectral.cap_measurable (moment_datum D H).1
  exact (congrArg Measurable (funext fun p : ↥(region S) => op_synthesis D hG H p.2)).mpr h1

theorem slice_bound {t : ℝ} (ht : t ∈ Icc 0 S) : D.sliceNorm t (fun p => ‖D.op G g p‖ₑ) ≤
    ENNReal.ofReal (coareaConst * 2^D.j * D.δ) * D.sectionNorm (fun p θ => ‖G p θ‖ₑ) * ‖g‖ₑ := by
  letI := FiniteDimensional.complete ℂ V
  obtain ⟨f,H⟩ := D.spectral.exists_representative g
  obtain ⟨hd,hm⟩ := moment_datum D H
  obtain ⟨-,-,-,-,-,h1,-⟩ := (ofPhase D.phase).fixed_coarea D.spectral.cap_measurable hd
    (amplitude_fixed D hG) (lapse_factor D).1 (lapse_factor D).2
  have h2 := norm_of_squares (h1 t ht).1 (h1 t ht).2
  have h3 : (ofPhase D.phase).sectionNorm D.cap (fun p θ => ‖G p θ‖ₑ) t ≤
      D.sectionNorm fun p θ => ‖G p θ‖ₑ := by
    rw [Aggregation.TensorCoarea.ofPhase_sectionNorm]
    refine iSup_le fun v => iSup₂_le fun θ hθ => ?_
    exact (PhaseSlab.OpticalSlab.section_le_secNorm (Q := D.toOpticalSlab) (p := 2) (θ := θ)
      (F := fun p => ‖G p θ‖ₑ) ht v).trans
        (secNorm_le_sectionNorm D (F := fun p θ => ‖G p θ‖ₑ) hθ)
  have h4 : D.sliceNorm t (fun p => ‖D.op G g p‖ₑ) = eLpNorm (fun x => synthesis
      ((ofPhase D.phase).phase (t,x)) (G (t,x)) f) 2 ((ofPhase D.phase).sliceVolume t) := by
    refine (eLpNorm_enorm _).trans ?_
    exact congrArg (fun F => eLpNorm F 2 _)
      (funext fun x => op_synthesis D hG H (p := (t,x)) ⟨ht,mem_univ x⟩)
  rw [h4,← cap_constant]
  refine h2.trans ?_
  calc _ ≤ (σ D.cap * ENNReal.ofReal (2*π) * ENNReal.ofReal (5/4))^(1/2:ℝ) *
        D.sectionNorm (fun p θ => ‖G p θ‖ₑ) * (ENNReal.ofReal (2*2^D.j) * ‖g‖ₑ) :=
        mul_le_mul' (mul_le_mul_right h3 _) hm
    _ = _ := by ring

theorem flat_bound : D.flatNorm (fun p => ‖D.op G g p‖ₑ) ≤
    ENNReal.ofReal (coareaConst * 2^D.j * D.δ) * D.faceNorm (fun p θ => ‖G p θ‖ₑ) * ‖g‖ₑ := by
  letI := FiniteDimensional.complete ℂ V
  obtain ⟨f,H⟩ := D.spectral.exists_representative g
  obtain ⟨hd,hm⟩ := moment_datum D H
  obtain ⟨-,-,-,-,-,-,h1,-⟩ := (ofPhase D.phase).fixed_coarea D.spectral.cap_measurable hd
    (amplitude_fixed D hG) (lapse_factor D).1 (lapse_factor D).2
  have h2 := norm_of_squares h1.1 h1.2
  have h3 : (ofPhase D.phase).faceNorm D.cap (fun p θ => ‖G p θ‖ₑ) ≤
      D.faceNorm fun p θ => ‖G p θ‖ₑ := by
    rw [Aggregation.TensorCoarea.ofPhase_faceNorm D.phase
      ((amplitude_fixed D hG).length_borel (ofPhase D.phase) D.spectral.cap_measurable)]
    refine iSup_le fun v => iSup₂_le fun θ hθ => ?_
    refine (le_iSup (fun v => eLpNorm (fun p => ‖G p θ‖ₑ) 2 (face D.phase v θ)) v).trans ?_
    exact ownNorm_le_faceNorm D (F := fun p θ => ‖G p θ‖ₑ) hθ
  have h4 : D.flatNorm (fun p => ‖D.op G g p‖ₑ) = eLpNorm (fun p => synthesis
      ((ofPhase D.phase).phase p) (G p) f) 2 (ofPhase D.phase).flatVolume := by
    refine (eLpNorm_enorm _).trans ?_
    rw [Aggregation.TensorCoarea.ofPhase_flat]
    refine eLpNorm_congr_ae ?_
    have h5 := (ofPhase D.phase).flat_ae
    rw [Aggregation.TensorCoarea.ofPhase_flat] at h5
    exact h5.mono fun p hp => op_synthesis D hG H hp
  rw [h4,← cap_constant]
  refine h2.trans ?_
  calc _ ≤ (σ D.cap * ENNReal.ofReal (2*π) * ENNReal.ofReal (5/4))^(1/2:ℝ) *
        D.faceNorm (fun p θ => ‖G p θ‖ₑ) * (ENNReal.ofReal (2*2^D.j) * ‖g‖ₑ) :=
        mul_le_mul' (mul_le_mul_right h3 _) hm
    _ = _ := by ring

end Bounds

/-- Lemma `st:fd136-4:coarea` for a fixed fibre. The integral `A_G g` is absolutely convergent and
is computed with every representative, it is Borel on the slab and on every slice and linear in the
datum, and its norms lose the factor `C_co Λδ` against the section and face norms of the amplitude.
Infinite norms are allowed. -/
theorem cap_coarea [NormedSpace ℂ V] [FiniteDimensional ℂ V] (hG : D.Amplitude G) :
    (∀ g f, D.spectral.Represents g f → ∀ p ∈ region S,
      IntegrableOn (fun ξ => (Complex.exp (Complex.I * ↑(‖ξ‖ * D.u (p.1,p.2,unit ξ))) * f ξ) •
        G p (unit ξ)) D.sector ∧
      D.op G g p = ∫ ξ in D.sector,
        (Complex.exp (Complex.I * ↑(‖ξ‖ * D.u (p.1,p.2,unit ξ))) * f ξ) • G p (unit ξ)) ∧
    (∀ g, StronglyMeasurable (fun p : ↥(region S) => D.op G g p) ∧
      ∀ t ∈ Icc 0 S, StronglyMeasurable fun x => D.op G g (t,x)) ∧
    (∀ p ∈ region S, ∀ (c : ℂ) (g g' : D.Data),
      D.op G (c • g + g') p = c • D.op G g p + D.op G g' p) ∧
    ∀ g, (∀ t ∈ Icc 0 S, D.sliceNorm t (fun p => ‖D.op G g p‖ₑ) ≤
        ENNReal.ofReal (coareaConst * 2^D.j * D.δ) * D.sectionNorm (fun p θ => ‖G p θ‖ₑ) * ‖g‖ₑ) ∧
      D.bulkNorm (fun p => ‖D.op G g p‖ₑ) ≤ D.flatNorm (fun p => ‖D.op G g p‖ₑ) ∧
      D.flatNorm (fun p => ‖D.op G g p‖ₑ) ≤
        ENNReal.ofReal (coareaConst * 2^D.j * D.δ) * D.faceNorm (fun p θ => ‖G p θ‖ₑ) * ‖g‖ₑ := by
  letI : MeasurableSpace V := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  letI := FiniteDimensional.proper ℂ V
  letI := FiniteDimensional.complete ℂ V
  refine ⟨fun g f H p hp => D.op_eq hG H hp,fun g => ?_,fun p hp c g g' => op_linear D hG hp c g g',
    fun g => ⟨fun t ht => slice_bound D hG g ht,bulk_le_flat D _,flat_bound D hG g⟩⟩
  have h1 := op_measurable D hG g
  refine ⟨h1.stronglyMeasurable,fun t ht => ?_⟩
  exact (LevelSlab.restrict_slice (f := D.op G g) h1 ht).stronglyMeasurable

end Curvature.Optical.CapProducts
