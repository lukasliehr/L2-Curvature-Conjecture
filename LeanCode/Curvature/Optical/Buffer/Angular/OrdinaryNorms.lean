import Curvature.Optical.Buffer.Angular.FaceTransfer
import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.Optical.Buffer.Angular.OrdinaryPointwise
import Curvature.Optical.Buffer.Angular.TraceSplit

/-!
# The ordinary norms of a face and the pointwise lists

For `st:fd115-1:ordinary`. The left side of the estimate on a face of the buffer. The norms on a
section are those of `L^q(P_t,dA_t)`, the bulk norms those of `dt dA_t`, and a list of fields has
the sum of the norms. At the points of the face the lengths of `d_Pb`, `∇N`, `τ`, `k`, `𝔞`, `∇b`,
`∇τ`, `c`, `dc` and `D_B^Pχ` are bounded by those of the fields of the broad ordinary lemma. The
identities `Lb = -bd`, `Lτ = -|χ|²-dτ` and `c = -□u` hold on the whole face, the caps included.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (amplitude)

/-- The list `𝓛 = (χ,k_P,ζ,κ,κ̄,d,ν,d_Pb,∇N,τ)`. -/
def fieldList : Fin 10 → OrdinaryLength :=
  ![.chi,.kP,.zeta,.kappa,.kappaBar,.d,.nu,.dPb,.gradN,.tau]

/-- The list `(Bb,Bτ,d_Pτ,∇b,∇τ,k,𝔞)`. -/
def derivativeList : Fin 7 → OrdinaryLength := ![.Bb,.Btau,.dPtau,.gradb,.gradtau,.k,.acc]

namespace Face

variable (f : Face) {S Λ : ℝ} (B : BufferSlab S Λ)

/-- The energy `E₀(F) = ‖F,∇_PF,D_L^PF‖₂ + ‖F(0)‖_{L²(P₀)} + ‖F(0)‖_{L⁴(P₀)}` from the lengths of
`F`, `∇_PF` and `D_L^PF`. -/
def firstEnergy (m m₁ m₂ : OrdinaryLength) : ℝ≥0∞ :=
  f.norm₂ B (f.ordinary B m) + f.norm₂ B (f.ordinary B m₁) + f.norm₂ B (f.ordinary B m₂) +
    f.sectionPower B 2 (f.ordinary B m) 0 + f.sectionPower B 4 (f.ordinary B m) 0

/-- The left side of the estimate `st:fd115-1:ordinary`. -/
def ordinarySum : ℝ≥0∞ :=
  (∑ i, ⨆ t ∈ Icc 0 S, (f.sectionPower B 2 (f.ordinary B (fieldList i)) t +
      f.sectionPower B 4 (f.ordinary B (fieldList i)) t)) +
    f.normT B (f.ordinary B .Btau) +
    (⨆ t ∈ Icc 0 S, ∑ i, f.sectionPower B 2 (f.ordinary B (derivativeList i)) t) +
    (f.firstEnergy B .chi .nablaChi .Lchi + f.firstEnergy B .zeta .nablaZeta .Lzeta) +
    (f.norm₂ B (f.ordinary B .BchiHat) + f.norm₂ B (f.ordinary B .Bchi) +
      f.norm₂ B (f.ordinary B .dc)) +
    ((⨆ p ∈ f.sheet B, f.ordinary B .tau p) + ⨆ p ∈ f.sheet B, f.ordinary B .c p)

variable {B} {p : ℝ × Space}

theorem ordinary_sum {n : ℕ} {c : ℝ≥0} {m : OrdinaryLength} (i : Fin n → OrdinaryLength)
    (h : ordinaryLength B.phase f.θ m p ≤ c * ∑ j, ordinaryLength B.phase f.θ (i j) p) :
    f.ordinary B m p ≤ c * ∑ j, f.ordinary B (i j) p := by
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul c.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_sum_of_nonneg fun j _ => ordinaryLength_nonneg _ _ _ _]
  rfl

section Points

variable (hp : p.1 ∈ Icc 0 S)
include hp

theorem gradN_list : f.ordinary B .gradN p ≤
    (1:ℝ≥0) * ∑ j, f.ordinary B (![.chi,.kP,.kappa,.zeta] j) p :=
  f.ordinary_sum _ (by
    have h := gradN_le B.phase f.θ hp
    simp only [Fin.sum_univ_four,NNReal.coe_one,one_mul]
    exact h.trans_eq (add_assoc _ _ _).symm)

theorem tau_list : f.ordinary B .tau p ≤ (2:ℝ≥0) * ∑ j, f.ordinary B (![.chi] j) p :=
  f.ordinary_sum _ (by
    simp only [Fin.sum_univ_one]
    exact tau_le B.phase f.θ hp)

theorem k_list : f.ordinary B .k p ≤
    (2:ℝ≥0) * ∑ j, f.ordinary B (![.kP,.kappa,.nu,.d] j) p :=
  f.ordinary_sum _ (by
    have h := second_form_le B.phase f.θ hp
    have h₁ := ordinaryLength_nonneg B.phase f.θ .kP p
    have h₂ := ordinaryLength_nonneg B.phase f.θ .nu p
    have h₃ := ordinaryLength_nonneg B.phase f.θ .d p
    simp only [Fin.sum_univ_four]
    change ordinaryLength B.phase f.θ .k p ≤ ordinaryLength B.phase f.θ .kP p +
      (2 * ordinaryLength B.phase f.θ .kappa p + (ordinaryLength B.phase f.θ .nu p +
        ordinaryLength B.phase f.θ .d p)) at h
    change _ ≤ 2 * (ordinaryLength B.phase f.θ .kP p + ordinaryLength B.phase f.θ .kappa p +
      ordinaryLength B.phase f.θ .nu p + ordinaryLength B.phase f.θ .d p)
    linarith)

theorem acc_list : f.ordinary B .acc p ≤
    (1:ℝ≥0) * ∑ j, f.ordinary B (![.kappa,.kappaBar,.nu,.d] j) p :=
  f.ordinary_sum _ (by
    have h := acceleration_le B.phase f.θ hp
    simp only [Fin.sum_univ_four,NNReal.coe_one,one_mul]
    exact h.trans_eq (add_assoc _ _ _).symm)

theorem dc_list : f.ordinary B .dc p ≤
    (1:ℝ≥0) * ∑ j, f.ordinary B (![.dPc,.Lc,.Bc] j) p :=
  f.ordinary_sum _ (by
    have h := differential_le B.phase f.θ hp fun q => amplitude B.phase q f.θ
    simp only [Fin.sum_univ_three,NNReal.coe_one,one_mul]
    exact h.trans_eq (add_assoc _ _ _).symm)

theorem Bchi_list : f.ordinary B .Bchi p ≤
    (1:ℝ≥0) * ∑ j, f.ordinary B (![.BchiHat,.Btau] j) p :=
  f.ordinary_sum _ (by
    simp only [Fin.sum_univ_two,NNReal.coe_one,one_mul]
    exact DP_chi_le B.phase f.θ hp _)

variable (hB : B.Charts 2)
include hB

theorem lapse_two : B.phase.b p f.θ ∈ Icc (1/2:ℝ) 2 := by
  have h := hB.b_mem p.1 hp p.2 f.θ
  rwa [show (2:ℝ)⁻¹ = 1/2 by norm_num] at h

theorem dPb_list : f.ordinary B .dPb p ≤ (2:ℝ≥0) * ∑ j, f.ordinary B (![.zeta,.kappa] j) p :=
  f.ordinary_sum _ (by
    simp only [Fin.sum_univ_two]
    exact lapse_slope B.phase f.θ hp (f.lapse_two hp hB))

theorem c_list : f.ordinary B .c p ≤ (2:ℝ≥0) * ∑ j, f.ordinary B (![.tau] j) p :=
  f.ordinary_sum _ (by
    have hb := f.lapse_two hp hB
    have h₀ : 0 < B.phase.b p f.θ := by linarith [hb.1]
    have h₁ : (B.phase.b p f.θ)⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) hb.1).trans_eq (by norm_num)
    simp only [Fin.sum_univ_one]
    change |(B.phase.b p f.θ)⁻¹ * PhaseSlab.tau B.phase p f.θ| ≤
      2 * |PhaseSlab.tau B.phase p f.θ|
    rw [abs_mul,abs_of_pos (inv_pos.mpr h₀)]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))

theorem gradb_list : f.ordinary B .gradb p ≤
    (2:ℝ≥0) * ∑ j, f.ordinary B (![.zeta,.kappa,.d,.Bb] j) p :=
  f.ordinary_sum _ (by
    have hb := f.lapse_two hp hB
    have h₁ := gradient_le B.phase f.θ hp (f := fun q => B.phase.b q f.θ)
      ((PositivePhase.comp_b (P := B.phase) (IsManifold.chart_mem_maximalAtlas f.θ)
        (PositivePhase.preferred_angle (mem_univ f.θ))).regular
          (PositivePhase.preferred_angle (mem_univ f.θ)))
    have h₂ := lapse_slope B.phase f.θ hp hb
    rw [outgoing_lapse B.phase f.θ hp,abs_neg,abs_mul,
      abs_of_pos (by linarith [hb.1] : 0 < B.phase.b p f.θ)] at h₁
    have h₃ : B.phase.b p f.θ * |(B.phase.jet p f.θ).d| ≤ 2 * |(B.phase.jet p f.θ).d| :=
      mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)
    have h₄ := abs_nonneg (B.phase.jet p f.θ).d
    have h₅ := abs_nonneg (diff (Time.Domain.closedInterval B.pos) (fun q => B.phase.b q f.θ) p
      (B.phase.B p f.θ))
    simp only [Fin.sum_univ_four]
    change _ ≤ 2 * (B.phase.size p f.θ (one (B.phase.jet p f.θ).zeta) +
      B.phase.size p f.θ (one (B.phase.jet p f.θ).kappa) + |(B.phase.jet p f.θ).d| +
        |diff (Time.Domain.closedInterval B.pos) (fun q => B.phase.b q f.θ) p
          (B.phase.B p f.θ)|)
    refine h₁.trans ?_
    linarith)

end Points

end Face

end Curvature.Optical.Buffer
