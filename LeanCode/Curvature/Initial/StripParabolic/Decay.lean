import Curvature.Initial.MeasurableScale

/-!
# Products of bounded jets with decaying jets

All derivatives are taken within the same closed time strip.
The auxiliary constants for individual jets are used only for
membership of the relevant Fourier paths.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Frobenius
open MeasurableScale (Data jet)

open MeasurableScale (Word direction)
open Parabolic.Continuation.Weight (power power_pos)

variable {r : ℝ} {f g : Label → ℝ} {w : Label}

def Decay (r : ℝ) (p : Label → ℝ) := ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ box r, ‖p z‖ ≤ A * power (-2) z.2

structure Bounded (r : ℝ) (m : Label → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ m (box r)
  bounded : ∀ l, ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ box r, ‖jet r m l z‖ ≤ A

theorem Decay.add (hf : Decay r f) (hg : Decay r g) : Decay r (f + g) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,fun z hz => ?_⟩
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le ..).trans (add_le_add (hf z hz) (hg z hz))

theorem jet_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Label → E) (l k : Word) : jet r p (l ++ k) = jet r (jet r p k) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,jet,ih]

theorem jet_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Label → E}
    (hr : -2 < r) (hp : ContDiffOn ℝ ∞ p (box r)) (l : Word) :
    ContDiffOn ℝ ∞ (jet r p l) (box r) := by
  induction l with
  | nil => exact hp
  | cons i l ih =>
    exact (ih.fderivWithin (Continuity.box_unique hr) (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply
      (contDiffOn_const (c := direction i))

theorem jet_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Label → E}
    (he : EqOn p q (box r)) (l : Word) : EqOn (jet r p l) (jet r q l) (box r) := by
  induction l with
  | nil => exact he
  | cons i l ih =>
    intro z hz
    exact DFunLike.congr_fun (fderivWithin_congr ih (ih hz)) _

theorem equivalent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Label → E}
    (hp : Data r p) (he : EqOn q p (box r)) : Data r q := by
  refine ⟨hp.lower,hp.upper,hp.smooth.congr he,fun l => ?_⟩
  obtain ⟨A,hA,ha⟩ := hp.decay l
  exact ⟨A,hA,fun z hz => by rw [jet_congr he l hz]; exact ha _ hz⟩

theorem jet_add (hr : -2 < r) (hf : ContDiffOn ℝ ∞ f (box r)) (hg : ContDiffOn ℝ ∞ g (box r))
    (l : Word) : EqOn (jet r (f+g) l) (jet r f l + jet r g l) (box r) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro z hz
    simp only [jet,Pi.add_apply]
    rw [fderivWithin_congr ih (ih hz),fderivWithin_add (Continuity.box_unique hr _ hz)
      ((jet_smooth hr hf l).differentiableOn (by simp) _ hz)
      ((jet_smooth hr hg l).differentiableOn (by simp) _ hz),add_apply]

theorem add (hf : Data r f) (hg : Data r g) : Data r (f+g) := by
  refine ⟨hf.lower,hf.upper,hf.smooth.add hg.smooth,fun l => ?_⟩
  obtain ⟨A,hA,ha⟩ := Decay.add (hf.decay l) (hg.decay l)
  exact ⟨A,hA,fun z hz => by rw [jet_add hf.lower hf.smooth hg.smooth l hz]; exact ha _ hz⟩

theorem differentiate (hf : Data r f) (k : Word) : Data r (jet r f k) := by
  refine ⟨hf.lower,hf.upper,hf.regular k,fun l => ?_⟩
  rw [← jet_append]
  exact hf.decay _

theorem Bounded.differentiate (hf : Bounded r f) (hr : -2 < r) (k : Word) :
    Bounded r (jet r f k) := by
  refine ⟨jet_smooth hr hf.smooth k,fun l => ?_⟩
  rw [← jet_append]
  exact hf.bounded _

theorem mul (hf : Bounded r f) (hg : Data r g) : Data r (f*g) := by
  refine ⟨hg.lower,hg.upper,hf.smooth.mul hg.smooth,fun l => ?_⟩
  induction l using List.reverseRecOn generalizing f g with
  | nil =>
    obtain ⟨A,hA,ha⟩ := hf.bounded []
    obtain ⟨B,hB,hb⟩ := hg.decay []
    refine ⟨A*B,mul_nonneg hA hB,fun z hz => ?_⟩
    rw [jet,Pi.mul_apply,norm_mul,mul_assoc]
    exact mul_le_mul (ha _ hz) (hb _ hz) (norm_nonneg _) hA
  | append_singleton l i ih =>
    let F := jet r f [i]
    let G := jet r g [i]
    have hF := hf.differentiate hg.lower [i]
    have hG := differentiate hg [i]
    have he : EqOn (jet r (f*g) [i]) (f*G + F*g) (box r) := by
      intro z hz
      simp only [jet,Pi.add_apply,Pi.mul_apply,F,G]
      rw [fderivWithin_mul (Continuity.box_unique hg.lower _ hz) (hf.smooth.differentiableOn (by simp) _ hz)
        (hg.smooth.differentiableOn (by simp) _ hz),
        add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,mul_comm (g z)]
    obtain ⟨A,hA,ha⟩ := Decay.add (ih hf hG) (ih hF hg)
    refine ⟨A,hA,fun z hz => ?_⟩
    rw [jet_append,jet_congr he l hz,jet_add (f := f*G) (g := F*g) hg.lower (hf.smooth.mul hG.smooth)
      (hF.smooth.mul hg.smooth) l hz]
    exact ha _ hz

def cast (f : Label → ℝ) : Label → ℂ := fun z => f z

theorem jet_cast (hf : Data r f) (l : Word) :
    EqOn (jet r (cast f) l) (cast (jet r f l)) (box r) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro z hz
    have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt z
      ((hf.regular l).differentiableOn (by simp) _ hz).hasFDerivWithinAt
    simp only [jet]
    rw [fderivWithin_congr ih (ih hz)]
    exact DFunLike.congr_fun (hd.fderivWithin (Continuity.box_unique hf.lower _ hz)) _

theorem cast_data (hf : Data r f) : Data r (cast f) := by
  refine ⟨hf.lower,hf.upper,Complex.ofRealCLM.contDiff.comp_contDiffOn hf.smooth,fun l => ?_⟩
  obtain ⟨A,hA,ha⟩ := hf.decay l
  refine ⟨A,hA,fun z hz => ?_⟩
  rw [jet_cast hf l hz,cast,Complex.norm_real]
  exact ha z hz

end Curvature.Initial.StripParabolic
