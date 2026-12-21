import Curvature.Einstein.State.Commutator
import Curvature.Einstein.State.Commuted
import Curvature.Einstein.State.Energy
import Curvature.Einstein.State.Limit.Bounds
import Curvature.Einstein.State.Recurrence

/-!
# Energy of a smooth frozen iterate

Lemma 27.31. The coefficient on the initial norm is the exact square
root of the ellipticity ratio. At order two the state driving the
coefficients is the only one with an a priori low-norm bound.

See `st:fd029-1:normalized-energy`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

open Reduction (E State)
open Sobolev (indices)

def initialFactor (L : Region) : ℝ := Real.sqrt (L.timeUpper / L.timeLower)

theorem one_le_initialFactor (L : Region) : 1 ≤ initialFactor L :=
  Real.one_le_sqrt.mpr (by rw [le_div_iff₀ L.timeLower_pos,one_mul]; exact L.timeLower_le_timeUpper)

theorem family_continuous {ι : Type*} {I : Set ℝ} (S : Finset ι) (F : ι → Field State)
    (hf : ∀ i ∈ S, L2Path I 0 (F i)) : ContinuousOn (familySize S F) I := by
  apply ContinuousOn.sqrt
  refine continuousOn_finsetSum S fun i hi => ?_
  obtain ⟨f,hc,he⟩ := hf i hi
  refine (hc.continuousOn.norm.pow 2).congr fun t ht => ?_
  change _ = ‖f t‖ ^ 2
  rw [Lp.norm_def,eLpNorm_congr_ae (he t ht)]

def EnergyEstimate (K L : Region) (r : ℕ) (H a : ℝ) : Prop :=
  ∀ {T : ℝ} {G : Field E} {V Y : Field State},
    SmoothPath K L T G V → Curve (Icc (-T) T) ⊤ Y → Solves T G V Y →
    (∀ s ∈ Icc (-T) T, size 2 (V s) ≤ H) → (3 ≤ r → ∀ s ∈ Icc (-T) T, size 2 (Y s) ≤ H) →
    ∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ t ∈ Icc 0 T,
      size r (Y (σ*t)) ≤ initialFactor L * size r (Y 0) +
        a * ∫ s in (0:ℝ)..t, size r (Y (σ*s)) + size r (V (σ*s))

theorem normalized_energy (K L : Region) (r : ℕ) (hr : 2 ≤ r) (H : ℝ) (hH : 1 ≤ H) :
    ∃ a : ℝ, 1 ≤ a ∧ EnergyEstimate K L r H a := by
  obtain ⟨C,hC,hc⟩ := commutator_bound K L r hr H hH
  let b := Energy.cost L H
  let a := max 1 (L.timeLower⁻¹ * (b+C))
  refine ⟨a,le_max_left _ _,?_⟩
  intro T G V Y h hy he hv hY σ hσ t ht
  let S := indices 3 r
  let F := jetForce G V Y
  let Z := fun α => jets α Y
  have hf (α) (_ : α ∈ S) : L2Path (Icc (-T) T) 0 (F α) :=
    ((h.force_jets hy α).of_le bot_le).l2
  have hd := h.energy H hv S Z F (fun α _ => hy.takeJet α) hf
    (fun α _ _ hu => h.jet_equation hy he α hu) hσ ht
  rw [show familySize S Z (σ*t) = _ from hy.familySize_jets r (Energy.maps hσ ht),
    show familySize S Z 0 = _ from hy.familySize_jets r h.zero_mem] at hd
  refine hd.trans (add_le_add_right ?_ _)
  let f := fun s => b * familySize S Z (σ*s) + familySize S F (σ*s)
  let w := fun s => size r (Y (σ*s)) + size r (V (σ*s))
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hz : ContinuousOn (familySize S Z) (Icc (-T) T) :=
    family_continuous _ _ fun α _ => ((hy.takeJet α).of_le bot_le).l2
  have hu : ContinuousOn f (Icc 0 t) :=
    ((continuousOn_const.mul (Recurrence.sign_continuous hσ hz)).add
      (Recurrence.sign_continuous hσ (family_continuous S F hf))).mono hi
  have hw : ContinuousOn w (Icc 0 t) :=
    ((Recurrence.sign_continuous hσ (hy.size_continuous r)).add
      (Recurrence.sign_continuous hσ (h.smooth.size_continuous r))).mono hi
  change L.timeLower⁻¹ * (∫ s in (0:ℝ)..t, f s) ≤ a * ∫ s in (0:ℝ)..t, w s
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht.1
    (continuousOn_const.mul hu |>.intervalIntegrable_of_Icc ht.1)
    (continuousOn_const.mul hw |>.intervalIntegrable_of_Icc ht.1) ?_
  intro s hs
  have hm := Energy.maps hσ (hi hs)
  have hc' : familySize S F (σ*s) ≤ C * (size r (V (σ*s)) + size r (Y (σ*s))) :=
    hc h hy hm (hv _ hm) (fun h₃ => hY h₃ _ hm)
  have hb : 0 ≤ b := Energy.cost_nonneg L H
  have hw' : 0 ≤ w s := add_nonneg (size_nonneg _ _) (size_nonneg _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hw')
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr L.timeLower_pos.le)
  dsimp only [f,w]
  rw [show familySize S Z (σ*s) = _ from hy.familySize_jets r hm]
  linarith only [hc',mul_nonneg hb (size_nonneg r (V (σ*s)))]

end Curvature.Einstein.Iteration
