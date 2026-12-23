import Curvature.Aggregation.CapTransfer.PhysicalCap
import Curvature.Aggregation.PreparedPrefix.Symbols

/-!
# Angular estimates imply the physical symbol and cap tests

Lemma `st:fd147-1:angular`. Without increments the partitioned cap integral of the amplitude
`G_{-1} = b⁻¹f_p` has one component. At every point of the closed slab the amplitude is bounded in
the angle and the integral converges absolutely, so that this component is the cap field `V_ν` of
the prefix. The bulk bound with `C_part` is the fourth row, for each centre separately. With the
reflection and the connection of the buffer all requirements of field (2) of
`st:fm147-2:physical-data` hold, with `C_phys^ang = max(1,2C_sym,2C_wt,C_part)`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.PhysicalInput

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Optical.Buffer (AngularCap)
open Optical.PhaseSlab (space slabVolume slabVolume_carrier)
open Spectral (Datum annulus)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : PhysicalChoices p} {S η h : ℝ} {D : PhysicalInput C S η}

/-- At a point of the closed slab the cap field `V_ν` is the only component of the partitioned
integral of the record for the amplitude `G_{-1}` without increments. -/
theorem Buffer.cap_field (K : D.Buffer h) (j r : ℕ) {f : Space → ℂ} (d : Datum (annulus (2^j)) f)
    {ν : Sphere} (hν : ν ∈ (D.system j).Γ) {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
    ‖D.V j r f ν q‖ = ‖(K.record j).systemFamily (D.system j) ν f _
      ((K.record j).tensor ν 0 ((K.record j).Ga (-1) r)) q‖ := by
  let R := K.record j
  let a : Sphere → PiLp 2 fun _ : Fin 0 → Fin 3 => ℂ := R.tensor ν 0 (R.Ga (-1) r) q
  let φ : Sphere → ℝ := fun θ => K.buffer.phase.u (q.1,q.2,θ)
  let L : (PiLp 2 fun _ : Fin 0 → Fin 3 => ℂ) →L[ℂ] ℂ :=
    PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 0 → Fin 3 => ℂ) default
  have ha : Continuous a :=
    AngularCap.tensor_continuous (D := R) hq ν 0 (R.symbols_continuous hq (-1) r).2.1
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  have hφ : Measurable φ := (Optical.PhaseSlab.phase_borel K.buffer.phase).of_uncurry_left
    (x := (⟨q,hq,mem_univ _⟩ : ↥(space (Time.Domain.closedInterval K.buffer.pos) Space)))
  have h₁ := Spectral.synthesis_map L (((D.system j).weighted_datum hν d).converges
    CapSystem.annulus_two hφ ha.stronglyMeasurable fun θ => hM θ (mem_univ θ)).frequency
  have h₂ : (fun θ => L (a θ)) = fun θ => (D.amplitude r q θ : ℂ) := by
    funext θ
    change TransportCap.power 0 _ ((R.Ga (-1) r q θ : ℝ) : ℂ) default = _
    rw [TransportCap.power_apply,Finset.univ_eq_empty,Finset.prod_empty,Complex.ofReal_one,one_smul,
      (K.symbols_eq j r hq θ).2.1]
  have h₃ : φ = fun θ => D.phase.u (q.1,q.2,θ) :=
    funext fun θ => K.samePhase.phase q.1 hq q.2 θ
  rw [h₂,h₃] at h₁
  refine (congrArg norm h₁.symm).trans ((CapTransfer.norm_scalar _ _).trans ?_)
  rw [← h₃]
  rfl

/-- The fourth row. For every macrocap, every datum supported there and every centre of the macrocap
`‖V_ν‖ ≤ C_part e_r γ_ν` in `L²(dV)`, also without separated pairs. -/
theorem Buffer.Estimates.caps {K : D.Buffer h} (H : K.Estimates) (j r : ℕ) (k : Fin C.caps.K₀)
    {f : Space → ℂ} (d : Datum ((D.system j).cell ((D.system j).Ω k)) f) {ν : Sphere}
    (hν : ν ∈ (D.system j).centres ((D.system j).Ω k)) :
    eLpNorm (D.V j r f ν) 2 D.dV ≤
      ENNReal.ofReal (C.tests.part * D.e r * (D.system j).γ f ν) := by
  have d' : Datum (annulus (2^j)) f := d.mono ((D.system j).cell_subset _)
  have hΓ : ν ∈ (D.system j).Γ := ((D.system j).mem_centres.mp hν).1
  have h₀ : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.datum.pos.le
  have h₁ := H.partitioned j r f d' ν hΓ
  rw [(K.symbols_eq j r (q := (0,0)) h₀ ν).2.2] at h₁
  rw [SignedPrefix.dV,← K.slab.slabVolume]
  refine (eLpNorm_congr_norm_ae ?_).trans_le h₁
  filter_upwards [slabVolume_carrier K.buffer.slab] with q hq using K.cap_field j r d' hΓ hq

/-- **Lemma** `st:fd147-1:angular`. On the branch `u₋` the prepared buffer with `h_br ≤ h_*`, the
symbol estimates and the partitioned bulk bound of its records imply field (2) of
`st:fm147-2:physical-data`. The bound `c_* ≤ min(c_F,c_{*,0})` belongs to the fixed choices. The
angular scalar is `-□u` by `Buffer.fields` and `SignedPrefix.wave_eq`. -/
theorem tests_of_angular (K : D.Buffer h) (hh : h ≤ C.tests.h) (H : K.Estimates) : D.Tests h where
  distortion := hh
  reflection _ ht x θ := K.reflection ht x θ
  connection i k l _ ht := K.connection i k l ht
  bounds _ := by
    obtain ⟨h₁,h₂,h₃⟩ := C.tests.le_phys
    have hη := D.size.1.le
    refine ⟨H.wave.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ hη)),
      H.gradients.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ hη)),
      fun r => (H.weight r).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right h₂ (D.e_pos r).le)),
      fun j r k f d ν hν => (H.caps j r k d hν).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (D.e_pos r).le)
          ((D.system j).γ_nonneg f ν)))⟩

end Curvature.Aggregation.PhysicalInput
