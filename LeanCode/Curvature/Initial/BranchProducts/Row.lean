import Curvature.Initial.BranchProducts.Product
import Curvature.Initial.ForcedStrip.Norms.Representative

/-!
# A single row of the time-dependent source

The classical product and time derivative are supplied as paths
in the integer spaces. Estimate their lower-order images on each
slice without differentiating a negative-order operator.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.BranchProducts
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open PlanarMultipliers (Field Core Second secondCost)
open Horizontal.FourierDerivative (part derivative)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open PlanarMultipliers (constant constant_one)
open Sharp.PlaneSobolev (C)

def cost := 2 * max (3 * constant) (C (1/2))

theorem one : 1 ≤ cost := by
  unfold cost
  linarith [constant_one,le_max_left (3*constant) (C (1/2))]

theorem sum_bound {b M : ℝ} {a : Fin 2 → Field} {f : Field} {u : Horizontal b}
    (hu : Represents f u) (he : ∀ y, f y = ∑ i, a i y)
    (hi : ∀ i, ∃ v : Horizontal b, Represents (a i) v ∧ ‖v‖ ≤ M) :
    ‖u‖ ≤ 2*M := by
  choose v hv hb using hi
  have hh : Represents f (∑ i, v i) := by
    rw [funext he]
    simpa only [one_smul,one_mul] using ForcedStrip.Norms.Represents.sum hv (fun _ => 1)
  rw [hu.unique hh]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i

variable {p q W dW : Field} {P Q V dV : Horizontal 3} {K dK : Fin 2 → Field} {σ : ℝ}

theorem row_bound (hp : Represents p P) (hW : Represents W V)
    (sp : ContDiff ℝ ∞ p) (hK : ∀ i, Second (K i)) (hk : ∀ i, secondCost (K i) ≤ 3 * σ)
    (hσ : 0 ≤ σ) (hrow : ∀ y, W y = ∑ i, K i y * part i p y)
    {t b : ℝ} (ht : t ≤ 3) (he : t-1 = b) (hb : |b| ≤ 3/2) (hb' : b ≤ 3) :
    ‖Hs.lower hb' V‖ ≤ cost * σ * ‖Hs.lower ht P‖ := by
  refine (sum_bound (a := fun i => K i * part i p) (hW.lower hb') hrow
    (fun i => coefficient_term i hp sp (hK i) (hk i) ht he hb)).trans ?_
  rw [cost]
  calc
    _ = 2 * (3 * constant) * σ * ‖Hs.lower ht P‖ := by ring
    _ ≤ _ := by gcongr; exact le_max_left ..

theorem row (hp : Represents p P) (hq : Represents q Q)
    (hW : Represents W V) (hdW : Represents dW dV)
    (sp : ContDiff ℝ ∞ p) (sq : ContDiff ℝ ∞ q)
    (hK : ∀ i, Second (K i)) (hk : ∀ i, secondCost (K i) ≤ 3 * σ)
    (hdK : ∀ i, MemLp (dK i) 4 volume) (hdk : ∀ i, lpNorm (dK i) 4 volume ≤ σ)
    (hσ : 0 ≤ σ) (hrow : ∀ y, W y = ∑ i, K i y * part i p y)
    (hrow' : ∀ y, dW y = ∑ i, (K i y * part i q y + dK i y * part i p y)) :
    ‖Hs.lower (by norm_num : (0:ℝ) ≤ 3) V‖ ≤
      cost * σ * ‖Hs.lower (by norm_num : (1:ℝ) ≤ 3) P‖ ∧
    ‖Hs.lower (by norm_num : (-1/2:ℝ) ≤ 3) V‖ ≤
      cost * σ * ‖Hs.lower (by norm_num : (1/2:ℝ) ≤ 3) P‖ ∧
    ‖Hs.lower (by norm_num : (-3/2:ℝ) ≤ 3) dV‖ ≤
      cost * σ * (‖Hs.lower (by norm_num : (-1/2:ℝ) ≤ 3) Q‖ +
        ‖Hs.lower (by norm_num : (1:ℝ) ≤ 3) P‖) := by
  refine ⟨row_bound hp hW sp hK hk hσ hrow _ (by norm_num) (by norm_num) _,
    row_bound hp hW sp hK hk hσ hrow _ (by norm_num) (by norm_num) _,?_⟩
  let X := ‖Hs.lower (by norm_num : (-1/2:ℝ) ≤ 3) Q‖
  let Y := ‖Hs.lower (by norm_num : (1:ℝ) ≤ 3) P‖
  let B := max (3*constant) (C (1/2))
  have h₁ (i : Fin 2) : ∃ v : Horizontal (-3/2), Represents (K i * part i q) v ∧
      ‖v‖ ≤ B * σ * X := by
    obtain ⟨u,hu,he⟩ := coefficient_term i hq sq (hK i) (hk i)
      (by norm_num : (-1/2:ℝ) ≤ 3) (by norm_num : (-1/2:ℝ) - 1 = -3/2) (by norm_num)
    refine ⟨u,hu,he.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    rw [← mul_assoc,mul_comm constant]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) hσ
  have h₂ (i : Fin 2) : ∃ v : Horizontal (-3/2), Represents (dK i * part i p) v ∧
      ‖v‖ ≤ B * σ * Y := by
    obtain ⟨_,u,hu,he⟩ := rate_term i hp sp (hdK i) (hdk i)
    exact ⟨u,hu,he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hσ) (norm_nonneg _))⟩
  choose U hU hU' using h₁
  choose T hT hT' using h₂
  have ha := ForcedStrip.Norms.Represents.sum hU (fun _ => 1)
  have hb := ForcedStrip.Norms.Represents.sum hT (fun _ => 1)
  simp only [one_smul,one_mul] at ha hb
  have hsum : Represents dW ((∑ i, U i) + ∑ i, T i) := by
    let a : Fin 2 → Field := ![fun y => ∑ i, K i y * part i q y,fun y => ∑ i, dK i y * part i p y]
    let z : Fin 2 → Horizontal (-3/2) := ![∑ i, U i,∑ i, T i]
    have hz (i : Fin 2) : Represents (a i) (z i) := by fin_cases i; exact ha; exact hb
    have hg := ForcedStrip.Norms.Represents.sum hz (fun _ => 1)
    rw [funext hrow']
    simpa only [Fin.sum_univ_two,one_mul,one_smul,a,z,Matrix.cons_val_zero,
      Matrix.cons_val_one,Finset.sum_add_distrib] using hg
  rw [((hdW.lower (by norm_num : (-3/2:ℝ) ≤ 3)).unique hsum)]
  refine (norm_add_le ..).trans ?_
  have hU'' := (norm_sum_le Finset.univ U).trans (Finset.sum_le_sum fun i _ => hU' i)
  have hT'' := (norm_sum_le Finset.univ T).trans (Finset.sum_le_sum fun i _ => hT' i)
  refine (add_le_add hU'' hT'').trans_eq ?_
  change _ = (2 * B) * σ * (X + Y)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Curvature.Initial.BranchProducts
