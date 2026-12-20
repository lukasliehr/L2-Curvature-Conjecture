import Curvature.Extension.Classical.Interior.Small
import Curvature.Extension.Classical.Interior.Absorb

/-!
# Induction on the derivative order for the exterior shells

The induction hypothesis is simultaneous on every shell. At each order
we first obtain the source estimate on all shells by absorption for a
single derivative. The correction estimate on the smaller shell can
then use that source estimate on the larger one.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

def SourceControl (H : Set X) (m : ℕ) (u : X → SourceValue) (B : ℝ) : Prop :=
  ∀ σ : Fin m → X, UnitDirections σ → lpNorm (jet σ u) 2 (volume.restrict H) ≤ B

def Induction (χ : Radial.Transition) (ε : ℝ) (m : ℕ) : Prop :=
  ∀ H : Shell, ∃ A : ℝ, 0 ≤ A ∧ ∀ {R E : ℝ} {u : X → SourceValue} {v : X → CorrectionValue},
    System χ R E u v → E ≤ ε → ∀ n : ℕ, n ≤ m →
      SourceControl H.carrier n u (A * E) ∧ Controls H.carrier n v (A * E)

variable {χ : Radial.Transition} {ε B : ℝ} {m : ℕ}

theorem Threshold.initial (hε : Threshold ε B) (χ : Radial.Transition) : Induction χ ε 0 := by
  intro H
  refine ⟨B,zero_le_one.trans hε.bound,?_⟩
  intro R E u v h _ n hn
  have hn' : n = 0 := by omega
  subst n
  constructor
  · intro σ _
    have he : jet σ u = u := funext fun _ => iteratedFDeriv_zero_apply _
    rw [he]
    exact (h.source_bound (H.subset.trans (subset_closure.trans closure_shellD_subset))).trans
      (le_mul_of_one_le_left h.nonneg hε.bound)
  · intro σ _
    have he : jet σ v = v := funext fun _ => iteratedFDeriv_zero_apply _
    rw [he]
    exact (hε.extension h).mono (H.subset.trans subset_closure) le_rfl

theorem Threshold.source_step (hε : Threshold ε B) (ih : Induction χ ε m) (H : Shell) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R E : ℝ} {u : X → SourceValue} {v : X → CorrectionValue},
    System χ R E u v → E ≤ ε → SourceControl H.carrier (m+1) u (C*E) := by
  obtain ⟨A,hA,hprev⟩ := ih H.larger
  obtain ⟨D,hD,hd⟩ := correction_bound H χ (m+1) hA
  obtain ⟨M,hM,hm⟩ := N_bounds
  let p := (m+1)+3
  let C := D + remainderConstant (m+1) M A
  have hC : 0 ≤ C := add_nonneg hD (remainder_nonneg _ hM hA)
  refine ⟨3 * C * (4 * p : ℝ)^p,by positivity,?_⟩
  intro R E u v h he σ hσ
  let f := jet σ u
  let F := fun t => lpNorm f 2 (volume.restrict (H.stage t))
  have hl (n : ℕ) (hn : n < m+1) := hprev h he n (by omega)
  have hc : ∀ t s, 0 ≤ t → s ≤ 1 → t < s →
      F t ≤ 1/2 * F s + C * ((s-t)^p)⁻¹ * E := by
    intro t s ht hs hts
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht,hts.le.trans hs⟩
    have hu := hd h ht hs hts (fun n hn => (hl n hn).1) σ hσ
    refine hε.step (by omega : 0 < m+1) h he (H.stage_compact ht') (H.stage_closure ht')
      hA hD lpNorm_nonneg (sub_pos.mpr hts) (by linarith) ?_ hσ hu hM hm
    exact fun n hn ξ hξ => ((hl n hn).2 ξ hξ).mono (H.stage_subset ht') le_rfl
  have hF (t) (ht : t ∈ Icc (0:ℝ) 1) : F t ≤ F 1 :=
    l2_subset (memLp_compact (H.stage_compact ⟨zero_le_one,le_rfl⟩)
      (jet_smooth h.source σ).continuous) (H.stage_mono ht.2)
  have hh := absorb (p := p) (by unfold p; omega) (fun _ _ => lpNorm_nonneg) hF hc
  simpa only [F,f,H.stage_zero] using hh

theorem Threshold.successor (hε : Threshold ε B) (ih : Induction χ ε m) :
    Induction χ ε (m+1) := by
  intro H
  obtain ⟨A,hA,ha⟩ := ih H
  obtain ⟨C,hC,hc⟩ := ih H.larger
  obtain ⟨D,hD,hd⟩ := hε.source_step ih H
  obtain ⟨F,hF,hf⟩ := hε.source_step ih H.larger
  obtain ⟨G,hG,hg⟩ := correction_bound H χ (m+1) hC
  have hn := near_nonneg
  let W := A + D + (nearConstant * F + G)
  refine ⟨W,by unfold W; positivity,?_⟩
  intro R E u v h he n hn'
  have he' := h.nonneg
  have h₀ : A * E ≤ W * E :=
    mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right hD) (add_nonneg (mul_nonneg hn hF) hG)) he'
  rcases lt_or_eq_of_le hn' with hl|rfl
  · obtain ⟨hs,hv⟩ := ha h he n (by omega)
    exact ⟨fun σ hσ => (hs _ hσ).trans h₀,
      fun σ hσ => (hv _ hσ).mono (Subset.refl _) h₀⟩
  constructor
  · intro σ hσ
    refine (hd h he _ hσ).trans (mul_le_mul_of_nonneg_right ?_ he')
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hA) (by positivity)
  · intro σ hσ
    have hh := hg h (t := 0) (s := 1) le_rfl le_rfl zero_lt_one
      (fun j hj => (hc h he j (by omega)).1) σ hσ
    rw [H.stage_zero,H.stage_one,sub_zero,one_pow,inv_one,mul_one] at hh
    refine hh.mono (Subset.refl _) ?_
    have h₁ := mul_le_mul_of_nonneg_left (hf h he σ hσ) hn
    rw [← mul_assoc] at h₁
    unfold W
    rw [add_mul _ (nearConstant * F + G),add_mul (nearConstant * F)]
    exact le_add_of_nonneg_of_le (by positivity) (add_le_add_left h₁ _)

theorem Threshold.induction (hε : Threshold ε B) (χ : Radial.Transition) (m : ℕ) :
    Induction χ ε m := by
  induction m with
  | zero => exact hε.initial χ
  | succ m ih => exact hε.successor ih

end Curvature.Extension.Classical.Interior
