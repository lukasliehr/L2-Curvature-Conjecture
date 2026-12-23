import Curvature.FIO.Face.Gradient
import Curvature.FIO.Face.NormBounds
import Curvature.FIO.Face.Pointwise
import Curvature.FIO.Face.Shear

/-!
# The common majorant of the differentiated source

For `st:p1-source:derivative`, step 2. With `X = |χ|`, `Y = |d|` and
`W = |d_Pb|+|Lb|+|Bb|+|d_Pτ|`, which dominates `|∇b|` and `|d_Pτ|`, the majorant is
`P = X+Y+|∇χ̃|+|∇d|+|∇τ|+(1+X+Y)W`. It is continuous on the closed slab times the sphere. The mixed
products of `st:fd140-1:mixed-products` give its `L²` bound on a face.
-/

open MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Dispersive.Rays (joint_B joint_L joint_chi joint_d joint_diff joint_tau)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab OrdinaryLength ordinaryLength ordinaryLength_nonneg)
open Optical.MassiveShear (chi_screen gradP_screen)
open Optical.PhaseSlab (joint_b)

section Majorant
variable {S K : ℝ} (B : BufferSlab S K)

/-- The names of the ray lengths `|d_Pb|`, `|Lb|`, `|Bb|`, `|d_Pτ|`. -/
def rayTerm : Fin 4 → OrdinaryLength := ![.dPb,.Lb,.Bb,.dPtau]

/-- `W = |d_Pb|+|Lb|+|Bb|+|d_Pτ|`. -/
def raySum (θ : Sphere) (p : ℝ × Space) : ℝ := ∑ i, ordinaryLength B.phase θ (rayTerm i) p

/-- The majorant `P = X+Y+|∇χ̃|+|∇d|+|∇τ|+(1+X+Y)W` with `X = |χ|` and `Y = |d|`. -/
def majorant (θ : Sphere) (p : ℝ × Space) : ℝ :=
  ordinaryLength B.phase θ .chi p + ordinaryLength B.phase θ .d p + gradChiLength B θ p +
    gradDLength B θ p + ordinaryLength B.phase θ .gradtau p +
    (1 + ordinaryLength B.phase θ .chi p + ordinaryLength B.phase θ .d p) * raySum B θ p

theorem gradChiLength_nonneg (θ : Sphere) (p : ℝ × Space) : 0 ≤ gradChiLength B θ p :=
  PhaseSlab.size_nonneg B.slab _

theorem gradDLength_nonneg (θ : Sphere) (p : ℝ × Space) : 0 ≤ gradDLength B θ p :=
  Real.sqrt_nonneg _

theorem raySum_nonneg (θ : Sphere) (p : ℝ × Space) : 0 ≤ raySum B θ p :=
  Finset.sum_nonneg fun i _ => ordinaryLength_nonneg B.phase θ (rayTerm i) p

theorem majorant_nonneg (θ : Sphere) (p : ℝ × Space) : 0 ≤ majorant B θ p := by
  have h (m) : 0 ≤ ordinaryLength B.phase θ m p := ordinaryLength_nonneg B.phase θ m p
  have h₁ := gradChiLength_nonneg B θ p
  have h₂ := gradDLength_nonneg B θ p
  have h₃ := raySum_nonneg B θ p
  have h₄ := h .chi
  have h₅ := h .d
  have h₆ := h .gradtau
  rw [majorant]
  positivity

/-! ### Continuity in the point and the angle -/

set_option quotPrecheck false in
local notation "𝓐" => (Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Sphere)

theorem continuous_chiLength : ContinuousOn
    (fun z : (ℝ × Space) × Sphere => ordinaryLength B.phase z.2 .chi z.1) 𝓐 := by
  change ContinuousOn (fun z : (ℝ × Space) × Sphere =>
    B.phase.size z.1 z.2 (two (B.phase.jet z.1 z.2).chi)) 𝓐
  have h := screen_size B (chi_screen B.phase)
  exact h

theorem continuous_dLength : ContinuousOn
    (fun z : (ℝ × Space) × Sphere => ordinaryLength B.phase z.2 .d z.1) 𝓐 := by
  change ContinuousOn (fun z : (ℝ × Space) × Sphere => |(B.phase.jet z.1 z.2).d|) 𝓐
  have h := scalar_size B joint_d
  exact h

theorem continuous_gradChiLength : ContinuousOn
    (fun z : (ℝ × Space) × Sphere => gradChiLength B z.2 z.1) 𝓐 := by
  change ContinuousOn (fun z : (ℝ × Space) × Sphere => PhaseSlab.size B.slab z.1
    (gradExt B.slab (fun q => two (B.phase.jet q z.2).chi) z.1)) 𝓐
  have h := gradExt_size B joint_chi
  exact h

theorem continuous_gradDLength : ContinuousOn
    (fun z : (ℝ × Space) × Sphere => gradDLength B z.2 z.1) 𝓐 := by
  change ContinuousOn (fun z : (ℝ × Space) × Sphere =>
    B.slab.length z.1 (B.slab.grad z.1 fun q => (B.phase.jet q z.2).d)) 𝓐
  have h := grad_size B joint_d
  exact h

theorem continuous_gradtauLength : ContinuousOn
    (fun z : (ℝ × Space) × Sphere => ordinaryLength B.phase z.2 .gradtau z.1) 𝓐 := by
  change ContinuousOn (fun z : (ℝ × Space) × Sphere =>
    B.slab.length z.1 (B.slab.grad z.1 fun q => PhaseSlab.tau B.phase q z.2)) 𝓐
  have h := grad_size B joint_tau
  exact h

theorem continuous_rayTerm (i : Fin 4) : ContinuousOn
    (fun z : (ℝ × Space) × Sphere => ordinaryLength B.phase z.2 (rayTerm i) z.1) 𝓐 := by
  fin_cases i
  · change ContinuousOn (fun z : (ℝ × Space) × Sphere =>
      B.phase.size z.1 z.2 (one (B.phase.gradP z.2 (fun q => B.phase.b q z.2) z.1))) 𝓐
    have h := screen_size B (gradP_screen joint_b)
    exact h
  · change ContinuousOn (fun z : (ℝ × Space) × Sphere => |diff
      (Time.Domain.closedInterval B.pos) (fun q => B.phase.b q z.2) z.1 (B.phase.L z.1 z.2)|) 𝓐
    have h := scalar_size B (joint_diff joint_b joint_L)
    exact h
  · change ContinuousOn (fun z : (ℝ × Space) × Sphere => |diff
      (Time.Domain.closedInterval B.pos) (fun q => B.phase.b q z.2) z.1 (B.phase.B z.1 z.2)|) 𝓐
    have h := scalar_size B (joint_diff joint_b joint_B)
    exact h
  · change ContinuousOn (fun z : (ℝ × Space) × Sphere => B.phase.size z.1 z.2
      (one (B.phase.gradP z.2 (fun q => PhaseSlab.tau B.phase q z.2) z.1))) 𝓐
    have h := screen_size B (gradP_screen joint_tau)
    exact h

theorem continuous_majorant : ContinuousOn
    (fun z : (ℝ × Space) × Sphere => majorant B z.2 z.1) 𝓐 :=
  ((((continuous_chiLength B).add (continuous_dLength B)).add (continuous_gradChiLength B)).add
    (continuous_gradDLength B)).add (continuous_gradtauLength B) |>.add
      (((continuousOn_const.add (continuous_chiLength B)).add (continuous_dLength B)).mul
        (continuousOn_finsetSum _ fun i _ => continuous_rayTerm B i))

/-! ### The norm on a face -/

variable {B} {θ : Sphere} (C : OpticalFace B θ) (z : ℝ)

/-- The majorant in `L²` of a face. -/
theorem majorant_bound {η M : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hS : ∀ i, C.normS z (ordinaryLength B.phase θ (rayTerm i)) ≤ ENNReal.ofReal (K * η))
    (hX : C.normQ z (ordinaryLength B.phase θ .chi) ≤ ENNReal.ofReal (K * η))
    (hY : C.normQ z (ordinaryLength B.phase θ .d) ≤ ENNReal.ofReal (K * η))
    (h₁ : NormBound (measure B θ z) 2 (ordinaryLength B.phase θ .chi) (M * η))
    (h₂ : NormBound (measure B θ z) 2 (ordinaryLength B.phase θ .d) (M * η))
    (h₃ : NormBound (measure B θ z) 2 (gradChiLength B θ) (M * η))
    (h₄ : NormBound (measure B θ z) 2 (gradDLength B θ) (M * η))
    (h₅ : NormBound (measure B θ z) 2 (ordinaryLength B.phase θ .gradtau) (M * η)) :
    NormBound (measure B θ z) 2 (majorant B θ) ((5 * M + 4 * K ^ 2 + 8 * K ^ 3) * η) := by
  have hK := B.one_le_Λ
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hm {f : ℝ × Space → ℝ} (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) :
      AEStronglyMeasurable f (measure B θ z) := Buffer.BufferSlab.face_measurable (B := B) hf z
  have cw (i) := at_angle (continuous_rayTerm B i) θ
  have hw (i : Fin 4) : NormBound (measure B θ z) 2 (ordinaryLength B.phase θ (rayTerm i))
      (K ^ 2 * η) := by
    refine ⟨by positivity,hm (cw i),(C.mixed_bound_real z (cw i)).trans ?_⟩
    refine (mul_le_mul_right (hS i) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hK₀]
    exact congrArg ENNReal.ofReal (by ring)
  have hp {f : ℝ × Space → ℝ} (hf : ContinuousOn f (Icc 0 S ×ˢ univ))
      (hQ : C.normQ z f ≤ ENNReal.ofReal (K * η)) (i : Fin 4) :
      NormBound (measure B θ z) 2 (fun p => f p * ordinaryLength B.phase θ (rayTerm i) p)
        (K ^ 3 * η) := by
    refine ⟨by positivity,hm (hf.mul (cw i)),(C.mixed_product_real z hf (cw i)).trans ?_⟩
    have hr : ENNReal.ofReal K ^ (1/2:ℝ) ≤ ENNReal.ofReal K :=
      (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr hK)
        (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq (ENNReal.rpow_one _)
    refine (mul_le_mul' hr (mul_le_mul' hQ (hS i))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hK₀]
    refine ENNReal.ofReal_le_ofReal ?_
    have : η * η ≤ η := by nlinarith
    calc K * (K * η * (K * η)) = K ^ 3 * (η * η) := by ring
      _ ≤ K ^ 3 * η := mul_le_mul_of_nonneg_left this (by positivity)
  have h := ((((((h₁.add h₂ one_le_two).add h₃ one_le_two).add h₄ one_le_two).add h₅
    one_le_two).add (NormBound.sum Finset.univ one_le_two fun i _ => hw i) one_le_two).add
      (NormBound.sum Finset.univ one_le_two fun i _ =>
        hp (at_angle (continuous_chiLength B) θ) hX i) one_le_two).add
      (NormBound.sum Finset.univ one_le_two fun i _ =>
        hp (at_angle (continuous_dLength B) θ) hY i) one_le_two
  have e : majorant B θ = fun p => ordinaryLength B.phase θ .chi p +
      ordinaryLength B.phase θ .d p + gradChiLength B θ p + gradDLength B θ p +
      ordinaryLength B.phase θ .gradtau p + ∑ i, ordinaryLength B.phase θ (rayTerm i) p +
      ∑ i, ordinaryLength B.phase θ .chi p * ordinaryLength B.phase θ (rayTerm i) p +
      ∑ i, ordinaryLength B.phase θ .d p * ordinaryLength B.phase θ (rayTerm i) p := by
    funext p
    rw [majorant,raySum,← Finset.mul_sum,← Finset.mul_sum]
    ring
  rw [e]
  refine h.weaken (le_of_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Majorant
end Curvature.FIO.Face
