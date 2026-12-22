import Curvature.Exterior.Normalized.Fields

/-!
# Normalized fields from metric and momentum defects

Lemma 70.32 (`st:fd094-2:normalized-jets`). The three normalized
outputs are compared on the same square-sum chart. For the affine
normal the metric terms cancel before estimating the jets, retaining
the full inverse power of the spatial scale.
-/

open Set
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section

namespace Curvature.Exterior.Normalized

open Angular (Space)
open Einstein (Mat)
open RoundJets (W Index omega U)
open Optical.JetProducts (jet)

variable {Λ L : ℝ}

/-- The bounds only require the hypotheses at the point being tested. -/
theorem pointwise (m : ℕ) (hΛ : 1 ≤ Λ) (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R R₀ S s ε : ℝ} {d : ScaledPhase Λ R R₀ S}
      {c : Index} {w : W}, s ∈ d.J → w.snd ∈ U → ε ∈ Icc (0:ℝ) 1 →
      jet m (fun y => d.h s y - 1) w.fst ≤ L * ε →
      ‖d.q s w.fst (omega c w.snd)‖ ≤ 1/4 →
      jet m (fun v : W => d.q s v.fst (omega c v.snd)) w ≤ L*ε/R →
      jet m (fun v => b d c s v - 1) w + jet m (N d c s + Ω c) w ≤ C*ε ∧
      jet m (N d c s - NStar d c s) w ≤ C*ε/R ∧
      jet m (N d c s) w + jet m (fun v => (b d c s v)⁻¹) w ≤ C := by
  obtain ⟨A,hA,hp⟩ := momentum m hl
  obtain ⟨B,_,hΩ⟩ := Ω_jet m
  let T := max (InverseJets.C 3 Λ (L^2) m) ‖(1 : Mat 3)‖
  let D := max A B
  have ht : 1 ≤ T := (InverseJets.one_le ..).trans (le_max_left _ _)
  have hd : 0 ≤ D := hA.le.trans (le_max_left _ _)
  obtain ⟨K,hK,h⟩ := compare m hΛ (ht.trans (le_add_of_nonneg_right
    (add_nonneg zero_le_one hd)))
  let C := max (2*K*(PhaseInverse.C m Λ L + L)) (max (K*L) (2*K))
  have hc : 2*K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,lt_of_lt_of_le (by positivity) hc,?_⟩
  intro R R₀ S s ε d c w hs hw he hh hq hj
  obtain ⟨hsP,hm,hjP⟩ := hp hs hw he hq hj
  obtain ⟨hg,hg'⟩ := metric_jets hs hl he hh
  have ht₁ : jet m (G d s) w ≤ T := hg.trans (le_max_left _ _)
  have ht₀ : jet m identity w ≤ T := (identity_jet m w).trans_le (le_max_right _ _)
  have hd₁ : jet m (P d c s) w ≤ D := hjP.trans (le_max_left _ _)
  have hd₀ : jet m (Ω c) w ≤ D := (hΩ c w hw).trans (le_max_right _ _)
  have hsG := (smooth_G hs).contDiffAt (x := w)
  have hsΩ := smooth_Ω c hw
  have hsym := (d.h_symmetric hs w.fst).inv
  have hcomp := d.G_bounds hs w.fst
  have h₁ := control hsG hsP hsym hcomp hm ht₁ hd₁
  have h₀ := control contDiffAt_const hsΩ Matrix.isSymm_one
    (SymbolJets.identity_comparable hΛ) (Ω_mem c w) ht₀ hd₀
  have ha := control hsG hsΩ hsym hcomp (Ω_mem c w) ht₁ hd₀
  obtain ⟨hu,hv⟩ := h h₁ h₀
  have hs₁ := h₁.fields_smooth hΛ
  refine ⟨(defects hs hs₁ (h₀.fields_smooth hΛ) m).trans ?_,
    (affine_defect hs hs₁ (ha.fields_smooth hΛ) m).trans ?_,
    (uniform hs hs₁ m).trans ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans hc)⟩
  · have hsizes := add_le_add hg' (hj.trans (size d hl he).1)
    refine (mul_le_mul_of_nonneg_left
      (hv.trans (mul_le_mul_of_nonneg_left hsizes hK.le)) (by norm_num)).trans ?_
    rw [← add_mul, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) he.1
  · have hv' := (h h₁ ha).2
    rw [sub_self,zero_jet,zero_add] at hv'
    refine (hv'.trans (mul_le_mul_of_nonneg_left hj hK.le)).trans ?_
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) he.1) d.scale_pos.le

/-- Lemma 70.32 on each chart, uniformly for the allowed data and both caps. -/
theorem estimate (m : ℕ) (hΛ : 1 ≤ Λ) (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R R₀ S ε : ℝ} (d : ScaledPhase Λ R R₀ S) (c : Index),
      ε ∈ Icc (0:ℝ) 1 →
      (∀ s ∈ d.J, ∀ Y ∈ ScaledPhase.D, jet m (fun y => d.h s y - 1) Y ≤ L*ε) →
      (∀ s ∈ d.J, ∀ w : W, w.fst ∈ ScaledPhase.B → w.snd ∈ U →
        ‖d.q s w.fst (omega c w.snd)‖ ≤ 1/4 ∧
        jet m (fun v : W => d.q s v.fst (omega c v.snd)) w ≤ L*ε/R) →
      ∀ s ∈ d.J, ∀ w : W, w.fst ∈ ScaledPhase.B → w.snd ∈ U →
        jet m (fun v => b d c s v - 1) w + jet m (N d c s + Ω c) w ≤ C*ε ∧
        jet m (N d c s - NStar d c s) w ≤ C*ε/R ∧
        jet m (N d c s) w + jet m (fun v => (b d c s v)⁻¹) w ≤ C := by
  obtain ⟨C,hC,h⟩ := pointwise m hΛ hl
  refine ⟨C,hC,?_⟩
  intro R R₀ S ε d c he hh hq s hs w hy hw
  obtain ⟨hp,hj⟩ := hq s hs w hy hw
  exact h hs hw he (hh s hs w.fst (ScaledPhase.B_subset_D hy)) hp hj

end Curvature.Exterior.Normalized
