import Curvature.FIO.Face.PrefixNorms

/-!
# Norms of the source and of its gradient on a prefix face

For `st:p1-source:derivative`, steps 2 and 3. The source of the symbol `χ₀τ(b-1)^r` of a prefix is
the shifted rate of `Face.SourceBounds`. On every face at an angle with the stated bounds the
majorant has `L²` norm at most a multiple of `η`, the expansion is of size `η` in `L^s` for
`s = 2,3,4,6`, and the area of the face in the ball `|x| ≤ 2R` of the cutoff is bounded.
-/

open Filter MeasureTheory Metric Polynomial Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.FIO.Face

open Aggregation
open Angular (Space Sphere)
open AngularCutoff (Weights.lapse Weights.powers Weights.volume Weights.lapse_eval)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab function_contDiff ordinaryLength ordinaryLength_nonneg)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ}

/-! ### The symbol of the prefix -/

/-- The source `G_ϖ = Lf + ϖ d f` of the symbol `f = χ₀τ(b-1)^r` of a signed prefix. -/
def prefixSource (X : SignedPrefix C S η) (r : ℕ) (ϖ : ℝ) (q : ℝ × Space) (θ : Sphere) : ℝ :=
  diff X.time (fun q => X.f r q θ) q (X.L q θ) + ϖ * ((X.phase.jet q θ).d * X.f r q θ)

variable {X : SignedPrefix C S η} {Kf Raff : ℝ} (h : X.FaceInput Kf Raff)

theorem prefix_symbol (r : ℕ) (θ : Sphere) :
    (fun q => X.f r q θ) = cutTau (prefixSlab h) θ C.χ₀ (Weights.lapse r) := by
  funext q
  change C.χ₀ q.2 * X.tau q θ * (X.b q θ - 1) ^ r =
    C.χ₀ q.2 * X.tau q θ * (Weights.lapse r).eval (X.b q θ)
  rw [(Weights.lapse_eval r _).1]

theorem prefix_source (r : ℕ) (ϖ : ℝ) (θ : Sphere) : (fun q => prefixSource X r ϖ q θ) =
    shiftedRate (prefixSlab h) θ C.χ₀ (Weights.lapse r) ϖ := by
  funext q
  have e := prefix_symbol h r θ
  change diff X.time (fun q => X.f r q θ) q (X.L q θ) +
      ϖ * ((X.phase.jet q θ).d * (fun q => X.f r q θ) q) = _
  rw [e]
  rfl

/-! ### The constants -/

/-- The bound of the `L²` norms of `|χ|, |d|, |∇χ̃|, |∇d|, |∇τ|`. -/
def firstConstant {Kf : ℝ} (hK : 1 ≤ Kf) (K₀ : ℝ) : ℝ := K₀ +
  shearConstant hK * (1 + (4 * K₀) ^ 2) + 7 * ((2 * Kf + 4 * K₀) + (2 * Kf + 4 * K₀) ^ 2)

/-- The bound of the `L²` norm of the majorant. -/
def majorantConstant {Kf : ℝ} (hK : 1 ≤ Kf) (K₀ : ℝ) : ℝ :=
  5 * firstConstant hK K₀ + 4 * Kf ^ 2 + 8 * Kf ^ 3

theorem firstConstant_ge {K₀ : ℝ} (hK : 1 ≤ Kf) (h₀ : 0 ≤ K₀) : K₀ ≤ firstConstant hK K₀ ∧
    shearConstant hK * (1 + (4 * K₀) ^ 2) ≤ firstConstant hK K₀ ∧
      7 * ((2 * Kf + 4 * K₀) + (2 * Kf + 4 * K₀) ^ 2) ≤ firstConstant hK K₀ := by
  have h₁ : 0 ≤ shearConstant hK * (1 + (4 * K₀) ^ 2) :=
    mul_nonneg (shearConstant_pos hK).le (by positivity)
  have h₂ : 0 ≤ 7 * ((2 * Kf + 4 * K₀) + (2 * Kf + 4 * K₀) ^ 2) := by
    have : 0 ≤ Kf := zero_le_one.trans hK
    positivity
  rw [firstConstant]
  refine ⟨?_,?_,?_⟩ <;> linarith

section Angle
variable {K₀ : ℝ} {θ : Sphere} (hθ : AngleBounds X K₀ θ) (v : ℝ)
include h hθ

/-- `‖P‖₂ ≤ Cη`. -/
theorem prefix_majorant : NormBound (X.faceMeasure v θ) 2 (majorant (prefixSlab h) θ)
    (majorantConstant h.one_le K₀ * η) := by
  have hη := X.size.1
  have hη₁ : η ≤ 1 := X.size.2.trans (by norm_num)
  have hK₀ : 0 ≤ K₀ := nonneg_of_mul_nonneg_left hθ.nonneg hη
  obtain ⟨g₁,g₂,g₃⟩ := firstConstant_ge h.one_le hK₀
  have hw {a b : ℝ} (hab : a ≤ b) : a * η ≤ b * η := mul_le_mul_of_nonneg_right hab hη.le
  have hS (i : Fin 4) : (prefixFace h θ).normS v (ordinaryLength (prefixSlab h).phase θ
      (rayTerm i)) ≤ ENNReal.ofReal (Kf * η) := by
    rw [prefix_normS]
    refine le_trans ?_ (h.rays v θ)
    fin_cases i
    · exact le_add_self
    · exact le_add_self.trans (le_self_add.trans le_self_add)
    · exact le_add_self.trans le_self_add
    · exact le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hX : (prefixFace h θ).normQ v (ordinaryLength (prefixSlab h).phase θ .chi) ≤
      ENNReal.ofReal (Kf * η) := by
    rw [prefix_normQ]
    exact le_self_add.trans (h.traces v θ)
  have hY : (prefixFace h θ).normQ v (ordinaryLength (prefixSlab h).phase θ .d) ≤
      ENNReal.ofReal (Kf * η) := by
    rw [prefix_normQ]
    exact le_add_self.trans (h.traces v θ)
  exact majorant_bound (prefixFace h θ) v hη hη₁ hS hX hY
    ((prefix_chi h hθ v (s := 2) (by simp)).weaken (hw g₁))
    ((prefix_d h hθ v (s := 2) (by simp)).weaken (hw g₁))
    ((prefix_shear h hθ v).1.weaken (hw g₂)) ((prefix_nonaffinity h hθ v).weaken (hw g₃))
    ((prefix_shear h hθ v).2.weaken (hw g₂))

omit h in
/-- The expansion in `L^s`, `s = 2,3,4,6`. -/
theorem prefix_tau (hf : X.FaceInput Kf Raff) {s : ℝ≥0∞} (hs : s ∈ ({2,3,4,6} : Set ℝ≥0∞)) :
    NormBound (X.faceMeasure v θ) s (fun q => |X.tau q θ|) (2 * (K₀ * η)) := by
  have hm : AEStronglyMeasurable (fun q => |X.tau q θ|) (X.faceMeasure v θ) :=
    prefix_measurable hf (at_angle (scalar_size (prefixSlab hf) Dispersive.Rays.joint_tau) θ) v θ
  have h₁ {s : ℝ≥0∞} (hs : s ∈ ({2,4,6} : Set ℝ≥0∞)) :
      NormBound (X.faceMeasure v θ) s (fun q => |X.tau q θ|) (2 * (K₀ * η)) := by
    refine ((prefix_chi hf hθ v hs).scale zero_le_two).dom hm ((prefix_ae v θ).mono fun q hq => ?_)
    rw [abs_abs]
    exact Buffer.tau_le X.phase θ hq
  rcases hs with rfl | rfl | rfl | rfl
  · exact h₁ (by simp)
  · refine (h₁ (s := 2) (by simp)).power (n := 3) ((prefix_ae v θ).mono fun q hq => ?_)
      (by norm_num)
    rw [abs_abs]
    exact (hθ.trace q hq).trans (by linarith [hθ.nonneg])
  · exact h₁ (by simp)
  · exact h₁ (by simp)

end Angle

/-! ### The area of the ball -/

/-- The area bound `4πK_f³R²` of the part of a face in the ball of the cutoff. -/
def ballArea (C : PrefixChoices p) (Kf : ℝ) : ℝ := 1 + 4 * Real.pi * Kf ^ 3 * C.R ^ 2

include h in
/-- The indicator of the ball `|x| ≤ 2R` in `L⁶` of a face. -/
theorem prefix_ball (v : ℝ) (θ : Sphere) : NormBound (X.faceMeasure v θ) 6
    ({q : ℝ × Space | ‖q.2‖ ≤ 2 * C.R}.indicator fun _ => (1:ℝ)) (ballArea C Kf) := by
  have hK := h.pos
  have h₀ : 0 ≤ 4 * Real.pi * Kf ^ 3 * C.R ^ 2 := by positivity
  have hR : 0 ≤ C.R := C.R_pos.le
  refine NormBound.indicator_one (measurableSet_le (by fun_prop) (by fun_prop))
    (le_add_of_nonneg_right h₀) ?_ (by norm_num)
  have h₁ := (h.chart θ).toSliceChart.face_ball h.compared
    (PositivePhase.smooth_phase (P := X.phase) (mem_univ θ)) v hR
  rw [TransportCap.face_phase X.phase (mem_univ θ) v] at h₁
  refine h₁.trans (ENNReal.ofReal_le_ofReal ?_)
  have h₂ : 4 * Real.pi * Kf ^ 3 * C.R ^ 2 * S ≤ 4 * Real.pi * Kf ^ 3 * C.R ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left X.datum.le_one h₀
  rw [ballArea]
  linarith

end Curvature.FIO.Face
