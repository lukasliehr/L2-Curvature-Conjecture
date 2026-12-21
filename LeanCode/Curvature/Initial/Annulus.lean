import Curvature.Initial.Annulus.Input
import Curvature.Extension.Reference

/-!
# Selected data and annulus witnesses

Definition 43.1 (`st:annulus:setting`). All four guarantees use
the same extension choices and the unique representatives at the
low threshold. The low estimate uses the sum of derivative norms,
whereas the tame estimate uses the square-sum convention.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.Initial.Annulus

open Extension.Classical (X Sym eSym B Choices Setup sumNorm multiNorm Mem p shellTransition)
open Extension.Classical.Boundary (Fields)
open Extension.Classical.Final (metricField AnnulusBound)

variable {c : Choices} (S : Setup c) (d : Input)

/-- No extra quantitative margin is needed to choose the smooth fields. -/
theorem selection (hd : d.η ≤ ENNReal.ofReal S.δ₀) :
    ∃! w : Fields c d.data S.s, w.Pointwise := by
  have he := S.low d.data (d.eta_eq.symm.trans_le hd)
  obtain ⟨w⟩ := Extension.Classical.Boundary.fields S.estimates S.branch he.1
  exact ⟨w,w.pointwise,fun _ _ => Subsingleton.elim _ _⟩

def selected (hd : d.η ≤ ENNReal.ofReal S.δ₀) : Fields c d.data S.s :=
  Classical.choose (selection S d hd).exists

theorem selected_unique (hd : d.η ≤ ENNReal.ofReal S.δ₀) (w : Fields c d.data S.s) :
    w = selected S d hd := Subsingleton.elim _ _

structure Guarantees (w : Fields c d.data S.s) (C : ℝ) (Cm T : ℕ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w.g ∧ ContDiff ℝ ∞ w.k
  metric : ∃ hg : IsRiemannian 𝓘(ℝ, X) (metricField w.g),
    hg.LengthComplete ∧ Initial.Constraints hg (metricField w.k)
  elliptic : Extension.Classical.Elliptic w.g
  agreement : EqOn w.g d.g (B 1) ∧ EqOn w.k d.k (B 1)
  weighted : Mem ⊤ 2 (-1/2) (fun x => w.g x - eSym) ∧ Mem ⊤ 1 (-3/2) w.k
  low : sumNorm ⊤ 2 (-1/2) (fun x => w.g x - eSym) + sumNorm ⊤ 1 (-3/2) w.k ≤
    ENNReal.ofReal C * d.η
  decay : ∀ x, p x ^ (1/2 : ℝ) * ‖w.g x - eSym‖ ≤ C * d.η.toReal
  annulus : ∀ m, cNorm shellTransition m (fun x => w.g x - eSym) +
    cNorm shellTransition m w.k ≤ ENNReal.ofReal (Cm m * d.η.toReal)
  tame : ∀ j, 2 ≤ j →
    multiNorm ⊤ j (-1/2) (fun x => w.g x - eSym) + multiNorm ⊤ (j-1) (-3/2) w.k ≤
      ENNReal.ofReal (T j) * d.data.D (j-2)
  scaled : ∀ m, AnnulusBound (fun x => w.g x - eSym) w.k m c.α (Cm m) d.η.toReal

structure Witness (δ : ℝ) where
  threshold : δ ∈ Ioc (0:ℝ) S.δ₀
  C : ℝ
  Cm : ℕ → ℝ
  T : ℕ → ℝ
  ge_one : 1 ≤ C
  annular_pos : ∀ m, 0 < Cm m
  tame_pos : ∀ j, 2 ≤ j → 0 < T j
  bounds : ∀ d : Input, ∀ h : d.η < ENNReal.ofReal δ,
    Guarantees S d (selected S d (h.le.trans (ENNReal.ofReal_le_ofReal threshold.2))) C Cm T

end Curvature.Initial.Annulus
