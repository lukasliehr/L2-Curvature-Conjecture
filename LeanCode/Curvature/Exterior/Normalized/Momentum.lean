import Curvature.Exterior.Normalized.Basic

/-!
# Comparing normalizations at lapse one

For `st:fd094-2:phase-value` use the fourth output with identity
metric to compare momentum lengths. For `st:fd094-2:normalized-jets`
the same comparison allows the metric and momentum to vary jointly.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.Normalized

open Angular (Space)
open Einstein (Mat)
open RoundJets (W Index omega U)
open Optical.PositiveMaps (Input Output comparison Φ)
open Optical.JetProducts (jet)
open Weighted.TensorChange (Comparable)

set_option synthInstance.maxSize 3072

def identity : W → Mat 3 := fun _ => 1
def input (G : W → Mat 3) (p : W → Space) := SymbolJets.args G (fun _ => 1) p
def fields (G : W → Mat 3) (p : W → Space) := Φ ∘ input G p

structure Control (m : ℕ) (Λ D : ℝ) (G : W → Mat 3) (p : W → Space) (w : W) : Prop where
  matrix : ContDiffAt ℝ ∞ G w
  momentum : ContDiffAt ℝ ∞ p w
  mem : input G p w ∈ comparison Λ
  bound : jet m (input G p) w ≤ D

variable {m : ℕ} {Λ D L : ℝ} {w : W} {p q : W → Space} {G F : W → Mat 3}

theorem control {A B : ℝ} (hg : ContDiffAt ℝ ∞ G w) (hp : ContDiffAt ℝ ∞ p w)
    (hs : (G w).IsSymm) (hc : Comparable (G w) Λ⁻¹ Λ) (hm : p w ∈ ScaledPhase.M)
    (hG : jet m G w ≤ A) (hP : jet m p w ≤ B) :
    Control m Λ (A + (1 + B)) G p w := by
  refine ⟨hg,hp,SymbolJets.member hs hc (by norm_num) ⟨hm.1.le,hm.2.le⟩,?_⟩
  refine (SymbolJets.args_jet (a := fun _ => 1) hg contDiffAt_const hp m).trans ?_
  rw [SymbolJets.constant,Real.norm_eq_abs,abs_one]
  exact add_le_add hG (add_le_add le_rfl hP)

theorem identity_jet (m : ℕ) (w : W) : jet m identity w = ‖(1 : Mat 3)‖ :=
  SymbolJets.constant m _ w

theorem Ω_mem (c : Index) (w : W) : Ω c w ∈ ScaledPhase.M := by
  simp only [ScaledPhase.M,mem_setOf,unit]
  norm_num

theorem Control.smooth (h : Control m Λ D G p w) : ContDiffAt ℝ ∞ (input G p) w :=
  SymbolJets.args_smooth h.matrix contDiffAt_const h.momentum

theorem Control.fields_smooth (h : Control m Λ D G p w) (hΛ : 1 ≤ Λ) :
    ContDiffAt ℝ ∞ (fields G p) w :=
  (Optical.PositiveMaps.smooth.contDiffAt
    (Optical.PositiveMaps.opened.mem_nhds (Optical.PositiveMaps.subset hΛ h.mem))).comp w h.smooth

theorem Control.difference (h : Control m Λ D G p w) (h' : Control m Λ D F q w) :
    jet m (input G p - input F q) w ≤ jet m (G - F) w + jet m (p - q) w := by
  have he := SymbolJets.args_jet (G := G - F) (a := fun _ => 0) (P := p - q)
    (h.matrix.sub h'.matrix) contDiffAt_const (h.momentum.sub h'.momentum) m
  rw [SymbolJets.constant,norm_zero,zero_add] at he
  rw [input,input,SymbolJets.args_sub,sub_self]
  exact he

theorem compare (m : ℕ) (hΛ : 1 ≤ Λ) (hd : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : W} {G F : W → Mat 3} {p q : W → Space},
      Control m Λ D G p w → Control m Λ D F q w →
      jet m (fields G p) w ≤ C ∧ jet m (fields G p - fields F q) w ≤
        C * (jet m (G - F) w + jet m (p - q) w) := by
  obtain ⟨C,hC,h⟩ := SymbolJets.compare m hΛ hd
  refine ⟨C,hC,?_⟩
  intro w G F p q h₁ h₂
  obtain ⟨ha,hb⟩ := h h₁.smooth h₂.smooth h₁.mem h₂.mem h₁.bound h₂.bound
  exact ⟨ha,hb.trans (mul_le_mul_of_nonneg_left (h₁.difference h₂) hC.le)⟩

theorem fourth {f : W → Output} (hf : ContDiffAt ℝ ∞ f w) (m : ℕ) :
    jet m (fun u => (f u).snd.snd) w ≤ jet m f w := by
  let L := WithLp.sndL 2 ℝ (WithLp 2 (ℝ × ℝ)) (WithLp 2 (Space × ℝ))
  exact (SymbolJets.snd (L.contDiff.contDiffAt.comp w hf) m).trans (SymbolJets.snd hf m)

theorem flat_fourth (p : W → Space) (w : W) : (fields identity p w).snd.snd = ‖p w‖ := by
  rw [fields,Function.comp_apply,input,SymbolJets.output (G := identity) Matrix.isSymm_one]
  change √(Star.μ 1 (p w)) = _
  rw [Star.μ, euclideanOperator_one, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem zero_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (w : W) :
    jet m (0 : W → E) w = 0 := (SymbolJets.constant m (0 : E) w).trans (norm_zero)

/-- The norm defect uses only the momentum bounds. The comparison
parameter in the positive map lemma is one for both arguments. -/
theorem norm_defect (m : ℕ) {L : ℝ} (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ R R₀ S s ε : ℝ} {d : ScaledPhase Λ R R₀ S}
      {c : Index} {w : W}, s ∈ d.J → w.snd ∈ U → ε ∈ Icc (0:ℝ) 1 →
      ‖d.q s w.fst (omega c w.snd)‖ ≤ 1/4 →
      jet m (fun v : W => d.q s v.fst (omega c v.snd)) w ≤ L*ε/R →
      jet m (fun v : W => ‖d.p s v.fst (omega c v.snd)‖ - ‖(omega c v.snd).val‖) w ≤
        C*ε/R := by
  obtain ⟨A,hA,hp⟩ := momentum m hl
  obtain ⟨B,_,hΩ⟩ := Ω_jet m
  have hd : 1 ≤ ‖(1:Mat 3)‖ + (1 + max A B) :=
    (le_add_of_nonneg_right (hA.le.trans (le_max_left _ _))).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨K,hK,h⟩ := compare m (le_refl (1:ℝ)) hd
  refine ⟨K * L, mul_pos hK (zero_lt_one.trans_le hl), ?_⟩
  intro Λ R R₀ S s ε d c w hs hw he hq hj
  obtain ⟨hsP,hm,hjP⟩ := hp hs hw he hq hj
  have hc := SymbolJets.identity_comparable (le_refl (1:ℝ))
  have h₁ := control (G := identity) (p := P d c s) contDiffAt_const hsP Matrix.isSymm_one
    hc hm (identity_jet m w).le (hjP.trans (le_max_left A B))
  have h₀ := control (G := identity) contDiffAt_const (smooth_Ω c hw) Matrix.isSymm_one
    hc (Ω_mem c w) (identity_jet m w).le ((hΩ c w hw).trans (le_max_right A B))
  have hv := (fourth ((h₁.fields_smooth le_rfl).sub (h₀.fields_smooth le_rfl)) m).trans
    (h h₁ h₀).2
  simp only [WithLp.sub_snd,flat_fourth,sub_self,zero_jet,zero_add] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left hj hK.le).trans_eq
    (by rw [← mul_div_assoc, ← mul_assoc]))

end Curvature.Exterior.Normalized
