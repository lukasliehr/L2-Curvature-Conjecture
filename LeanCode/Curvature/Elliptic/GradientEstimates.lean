import Curvature.Elliptic.GradientEstimates.Constants

/-!
# Global estimates in gradient norms

Lemma 7.19, `st:elliptic:potential-window:gradient`.
The chosen representative of the derivative of u has the gradient
D^α Du. The distinguished index can be chosen independently for
every positive coordinate of α.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.GradientEstimates
open Sobolev Mixed QuotientEnergy
open Weighted (degree degree_step)

variable {j m : ℕ} {a b : ℝ} {q : Field Mat} {F : L2Field Point} {r : L2Field ℝ}
    {u : DotH1 ℝ ℝ} {α η : MultiIndex 3}

def rhs (u : DotH1 ℝ ℝ) (r : L2Field ℝ) (F : L2Field Point) (m : ℕ) :=
  ‖u.gradient‖ + sobolevSize r m + sobolevSize F (m+1)

def P (q : Field Mat) (u : DotH1 ℝ ℝ) (r : L2Field ℝ) (F : L2Field Point)
    (α : MultiIndex 3) (k : Index) :=
  source k (jet r (α-unitIndex k)) (jet F α) q (jet u.gradient) α

def Identity (q : Field Mat) (u : DotH1 ℝ ℝ) (r : L2Field ℝ) (F : L2Field Point)
    (α : MultiIndex 3) (k : Index) : Prop :=
  MemLp (P q u r F α k) 2 volume ∧
  ∀ v : DotH1 ℝ ℝ, (∫ x, ⟪act q (jet u.gradient α) x,v.gradient x⟫) =
    -(∫ x, ⟪P q u r F α k x,v.gradient x⟫)

variable (h : Coefficients q a b m) (he : Equation q u.gradient r F)
    (hr : HasL2Partials m r) (hf : HasL2Partials (m+1) F)
    (hu : HasL2Partials (m+1) u.gradient)

include h he hr hf hu in
theorem identity_bound (hj : j ≤ m) (hα : degree α = j+1)
    (k : Index) (hk : α = η + unitIndex k) :
    Identity q u r F α k ∧
    a * n₂ (jet u.gradient α) ≤ rhs u r F m +
      (2 ^ (j+1) - 1) * maxOp q (j+1) * sobolevSize u.gradient j := by
  have hη : degree η ≤ m := by rw [hk,degree_step] at hα; omega
  have ht : degree α ≤ m+1 := by omega
  have hb := h.bounded (Nat.succ_le_succ hj)
  have hc := h.ellipticity hj
  have hM := maxOp_nonneg q (j+1)
  have hd (γ : MultiIndex 3) (hγ : degree γ ≤ j) :=
    jet_mem hu (α:=γ) (by omega)
  have h₀ (γ : MultiIndex 3) (hγ : degree γ ≤ degree α) :=
    jet_mem hu (α:=γ) (hγ.trans ht)
  have h₁ (γ : MultiIndex 3) (hγ : degree γ ≤ degree α) :=
    jet_weak hu (α:=γ) (hγ.trans ht)
  have hs := jet_mem hr hη
  have hJ := jet_mem hf ht
  have hg := jet_mem hu ht
  have hcorr := (correction_bound h.smooth hM hb hd hα).1
  obtain ⟨hp,hp'⟩ := source_bound h.smooth hM hb hd hα hs hJ k
  have hP : P q u r F α k = source k (jet r η) (jet F α) q (jet u.gradient) α := by
    have hu' : α-unitIndex k = η := by
      rw [hk]; funext i; simp only [Pi.sub_apply,Pi.add_apply, Nat.add_sub_cancel]
    rw [P,hu']
  have hi : Identity q u r F α k := by
    rw [Identity,hP]
    exact ⟨hp,energy_order he h.smooth h₁ k hk (jet_weak hr hη) (jet_weak hf ht)
      (mem_action hc hg) hcorr hJ hs⟩
  obtain ⟨w,-,hw⟩ := order_energy h₀ h₁
  refine ⟨hi,(test_energy hc hi.1 hg hi.2 ⟨w,hw⟩).trans ?_⟩
  rw [hP]
  exact hp'.trans (add_le_add (add_le_add
    ((jet_size r hη).trans (le_add_of_nonneg_left (norm_nonneg _))) (jet_size F ht)) le_rfl)

include h he hr hf hu in
theorem bound (hj : j ≤ m+1) :
    sobolevSize u.gradient j ≤ constant a (maxOp q) j * rhs u r F m := by
  induction j with
  | zero =>
    rw [sobolevSize,total_zero,constant,one_mul,jet,Weighted.derivative_zero,n₂,← Lp.norm_def]
    exact (le_add_of_nonneg_right (size_nonneg r m)).trans
      (le_add_of_nonneg_right (size_nonneg F (m+1)))
  | succ j ih =>
    have hR : 0 ≤ rhs u r F m :=
      add_nonneg (add_nonneg (norm_nonneg _) (size_nonneg _ _)) (size_nonneg _ _)
    apply recurrence h.lower hR (fun _ => n₂_nonneg _) (maxOp_nonneg _ _)
      (ih (by omega))
    intro α hα
    induction α using index_induction with
    | base => simp at hα
    | step η k _ => exact (identity_bound h he hr hf hu (by omega) hα k rfl).2

include h he hr hf in
theorem gradient_estimates :
    HasL2Partials (m+1) u.gradient ∧
    sobolevSize u.gradient (m+1) ≤ constant a (maxOp q) (m+1) * rhs u r F m ∧
    ∀ α : MultiIndex 3, 1 ≤ degree α → degree α ≤ m+1 →
      ∃ w : DotH1 ℝ ℝ, HasWeakPartial ⊤ α u.value w.value ∧
        jet u.gradient α =ᵐ[volume] w.gradient ∧
        ∀ k : Index, 0 < α k → Identity q u r F α k := by
  have hU := gradient_regular (h.ellipticity le_rfl) (h.bounded le_rfl) he hr hf le_rfl
  refine ⟨hU,bound h he hr hf hU le_rfl,?_⟩
  intro α hlo hhi
  obtain ⟨w,hw,hg⟩ := order_energy (α:=α) (D := jet u.gradient)
    (fun _ hd => jet_mem hU (hd.trans hhi)) (fun _ hd => jet_weak hU (hd.trans hhi))
  refine ⟨w,hw,hg,fun k hk => ?_⟩
  have heq : α = α-unitIndex k + unitIndex k := by
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,unitIndex,Pi.single_apply]
    split_ifs with hi
    · subst i; omega
    · simp
  exact (identity_bound h he hr hf hU (j := degree α - 1) (by omega) (by omega) k heq).1

end Curvature.Elliptic.GradientEstimates
