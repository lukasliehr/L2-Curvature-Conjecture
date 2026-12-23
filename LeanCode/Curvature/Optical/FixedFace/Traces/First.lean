import Curvature.Optical.FixedFace.Traces.Planar
import Curvature.Optical.PlaneEnergy.First
import Curvature.Optical.PlaneEnergy.Hodge.Slab

/-!
# First energy traces with a physical cap

Lemma `st:a19-ordinary-incoming:traces`. The weighted energy is at most the
energy with bulk measure `dt dA_t`, so the plane lemma bounds both mixed ray
norms. Continuity on closed rays gives the cap suprema, including both ends.
On almost every section the planar embedding of `H¹` into `L⁸` applies to
the magnitude. All sizes are extended, so a finite energy need not be assumed.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.FixedFace.Traces

open Sharp (X time slab tx)
open Sharp.Frame (SlabField Smooth)
open PlaneEnergy (firstCost firstCost_pos)
open RaySup (strip)

variable {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ} {F : SlabField 0 r}

/-- The magnitude and its two derivative sizes satisfy the scalar inequalities. -/
theorem control (hf : Smooth s F) :
    RaySup.Control s K (H.length F) (RaySup.temporal (H.listDerivative F))
      (H.length (H.gradient F)) := by
  have d := (H.pairing hf).control H.time.1 H.weighted.sections (H.P 0).one_le
    fun z _ v => ((H.P z.1).bounds z.2 v).2
  rw [H.length_list,H.spatial_list] at d
  exact d

theorem energy_le (F : SlabField 0 r) : H.E F ≤ H.E₀ F :=
  add_le_add (add_le_add (add_le_add (add_le_add (eLpNorm_mono_measure _ H.ν_le)
    (eLpNorm_mono_measure _ H.ν_le)) (eLpNorm_mono_measure _ H.ν_le)) le_rfl) le_rfl

private theorem parts (F : SlabField 0 r) :
    eLpNorm (H.length F) 2 H.μ + eLpNorm (H.length (H.gradient F)) 2 H.μ ≤ H.E₀ F ∧
      H.cap F 2 + H.bulk (H.DL F) 2 ≤ H.E₀ F := by
  have h : H.E₀ F = eLpNorm (H.length F) 2 H.μ + eLpNorm (H.length (H.gradient F)) 2 H.μ +
    eLpNorm (H.length (H.DL F)) 2 H.μ + H.cap F 2 + H.cap F 4 := rfl
  constructor
  · rw [h,add_assoc,add_assoc]
    exact le_self_add
  · rw [h,add_comm (H.cap F 2)]
    refine le_trans (add_le_add ?_ le_rfl) le_self_add
    exact (eLpNorm_mono_measure _ H.ν_le).trans le_add_self

theorem mixed_two (hf : Smooth s F) : H.mixed F 2 ≤ ENNReal.ofReal (firstCost K) * H.E₀ F :=
  (H.first_two hf).trans (mul_le_mul_right (parts H F).2 _)

theorem mixed_four (hf : Smooth s F) :
    H.mixed F 4 + H.bulk F 4 ≤ ENNReal.ofReal (firstCost K) * H.E₀ F :=
  (H.first_four hf).trans (mul_le_mul_right (energy_le H F) _)

theorem bulk_four (hf : Smooth s F) :
    eLpNorm (H.length F) 4 H.μ ≤ ENNReal.ofReal (2 * firstCost K) * H.E₀ F := by
  have h : eLpNorm (H.length F) 4 H.μ ≤ 2 * H.bulk F 4 := by
    refine (eLpNorm_mono_measure _ H.μ_le).trans ?_
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num),smul_eq_mul]
    have hq : (2:ℝ≥0∞) ^ (1/(4:ℝ≥0∞)).toReal ≤ 2 := by
      refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two ?_).trans_eq (ENNReal.rpow_one 2)
      rw [one_div,ENNReal.toReal_inv]
      norm_num
    exact mul_le_mul' hq le_rfl
  refine h.trans ?_
  rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat,mul_assoc]
  exact mul_le_mul_right (le_add_self.trans (mixed_four H hf)) _

/-- The norms on every section, including both caps, for one exponent. -/
theorem cap_le (hf : Smooth s F) {p : ℝ≥0∞} (hp : 1 ≤ p) {t : ℝ} (ht : t ∈ Icc 0 s) :
    eLpNorm (fun x => H.length F (t,x)) p (H.area t) ≤ ENNReal.ofReal K * H.mixed F p := by
  rw [← H.xt_mixed hf]
  exact H.weighted.cap_le (H.length_continuous hf) hp ht

private theorem slab_two (f : ℝ × X → ℝ) :
    eLpNorm f 2 (slab s) ≤ ENNReal.ofReal K * eLpNorm f 2 H.μ := by
  refine (Sharp.Frame.slab_norm (T := s) H.P f 2).2.trans (mul_le_mul_left ?_ _)
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le (H.P 0).one_le ?_).trans_eq
    (Real.rpow_one K))
  norm_num

/-- The square integral in time of the `L⁸` norms with respect to `dy`. -/
theorem tx_eight (hf : Smooth s F) :
    tx s 2 8 (H.length F) ≤ ENNReal.ofReal (4*√8*(K*(1 + √2*√K))) * H.E₀ F := by
  have hk := (H.P 0).pos
  have h := mixed_bound (control H hf) (r := 8) (by norm_num)
  rw [ENNReal.ofReal_ofNat] at h
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (p := 4*√8) (by positivity),mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_mul hk.le,ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
    mul_assoc]
  refine le_trans (add_le_add (slab_two H _) (mul_le_mul_right (slab_two H _) _))
    (le_trans ?_ (mul_le_mul_right (mul_le_mul_right (parts H F).1 _) _))
  rw [mul_left_comm,← mul_add]
  refine mul_le_mul_right ?_ _
  rw [add_mul,one_mul]
  exact add_le_add le_self_add (mul_le_mul_right le_add_self _)

/-- A constant for all the traces, depending only on the metric comparison. -/
def traceCost (K : ℝ) := firstCost K * (4 + 2*K) + 4*√8*(K*(1 + √2*√K))

theorem traceCost_pos (hK : 1 ≤ K) : 0 < traceCost K := by
  have := firstCost_pos hK
  have : 0 < K := zero_lt_one.trans_le hK
  unfold traceCost
  positivity

theorem first_traces (hf : Smooth s F) :
    H.mixed F 2 + H.mixed F 4 + tx s 2 8 (H.length F) + eLpNorm (H.length F) 4 H.μ +
      (⨆ t ∈ Icc 0 s, (eLpNorm (fun x => H.length F (t,x)) 2 (H.area t) +
        eLpNorm (fun x => H.length F (t,x)) 4 (H.area t))) ≤
      ENNReal.ofReal (traceCost K) * H.E₀ F := by
  have hK := (H.P 0).one_le
  have hk := (H.P 0).pos
  have hc := firstCost_pos hK
  have h2 := mixed_two H hf
  have h4 : H.mixed F 4 ≤ ENNReal.ofReal (firstCost K) * H.E₀ F :=
    le_self_add.trans (mixed_four H hf)
  have hs : (⨆ t ∈ Icc 0 s, (eLpNorm (fun x => H.length F (t,x)) 2 (H.area t) +
      eLpNorm (fun x => H.length F (t,x)) 4 (H.area t))) ≤
      ENNReal.ofReal (firstCost K * (2*K)) * H.E₀ F := by
    refine iSup₂_le fun t ht => (add_le_add (cap_le H hf one_le_two ht)
      (cap_le H hf (by norm_num) ht)).trans ?_
    rw [← mul_add]
    refine (mul_le_mul_right (add_le_add h2 h4) _).trans_eq ?_
    rw [mul_left_comm (firstCost K),ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_ofNat]
    ring
  refine (add_le_add (add_le_add (add_le_add (add_le_add h2 h4) (tx_eight H hf))
    (bulk_four H hf)) hs).trans_eq ?_
  rw [← add_mul,← add_mul,← add_mul,← add_mul,← ENNReal.ofReal_add hc.le hc.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine congrArg (fun c => ENNReal.ofReal c * H.E₀ F) ?_
  unfold traceCost
  ring

/-- The constant is chosen before the plane, its duration, the rank and the field.
For a finite energy the bound holds in the real numbers. -/
theorem physical_traces (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ {s : ℝ} (H : PlaneEnergy K s) {r : ℕ} {F : SlabField 0 r}, Smooth s F →
      H.mixed F 2 + H.mixed F 4 + tx s 2 8 (H.length F) + eLpNorm (H.length F) 4 H.μ +
        (⨆ t ∈ Icc 0 s, (eLpNorm (fun x => H.length F (t,x)) 2 (H.area t) +
          eLpNorm (fun x => H.length F (t,x)) 4 (H.area t))) ≤ ENNReal.ofReal C * H.E₀ F :=
  ⟨traceCost K,traceCost_pos hK,fun H _ _ hf => first_traces H hf⟩

end Curvature.Optical.FixedFace.Traces
