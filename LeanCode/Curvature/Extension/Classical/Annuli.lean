import Curvature.Extension.Classical.Arrays
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Exterior scales and cutoff

Definition 42.10, `st:classical-extension:annuli-def`, part08.tex lines
899–918. A single smooth annular cutoff is chosen before the outer
scale and before the input fields.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical

abbrev Pair (F G : Type*) := WithLp 2 (F × G)
abbrev CorrectionValue := Pair Sym Sym0
abbrev SourceValue := Pair ℝ X

def radius (j : ℕ) : ℝ := 2 ^ j
def envelope (δ : ℝ) (j : ℕ) := δ * radius j ^ (-1 / 2 : ℝ)

theorem radius_ge_eight {j : ℕ} (hj : 3 ≤ j) : 8 ≤ radius j := by
  exact (show (8 : ℝ) = 2 ^ 3 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hj)

/-- The upper field is left unchanged in size, while the lower field has
one power of the spatial scale. -/
def rescalePair {F G : Type*} [SMul ℝ G] (R : ℝ) (z : X → Pair F G) (x : X) : Pair F G :=
  WithLp.toLp 2 ((z (R • x)).ofLp.1, R • (z (R • x)).ofLp.2)

abbrev rescaleCorrection (R : ℝ) (z : X → CorrectionValue) : X → CorrectionValue :=
  rescalePair R z

def rescaleSource (R : ℝ) (f : X → SourceValue) (x : X) : SourceValue :=
  R ^ 2 • f (R • x)

def shellA : Set X := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4}
def shellTransition : Set X := {x | 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 4}
def shellG := annulus (1 / 3) 8
def shellD := annulus (5 / 12) 6

theorem shellA_subset : shellA ⊆ (shellD : Set X) :=
  fun _ hx => ⟨lt_of_lt_of_le (by norm_num : (5 : ℝ) / 12 < 1 / 2) hx.1,
    lt_of_le_of_lt hx.2 (by norm_num)⟩

theorem closure_shellD_bound :
    closure (shellD : Set X) ⊆ {x | 5 / 12 ≤ ‖x‖ ∧ ‖x‖ ≤ 6} :=
  closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩) (isClosed_Icc.preimage continuous_norm)

theorem closure_shellD_subset : closure (shellD : Set X) ⊆ (shellG : Set X) := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := closure_shellD_bound hx
  exact ⟨lt_of_lt_of_le (by norm_num : (1 : ℝ) / 3 < 5 / 12) h₁,
    lt_of_le_of_lt h₂ (by norm_num)⟩

theorem shellA_compact : IsCompact shellA :=
  (isCompact_closedBall (0 : X) 4).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun _ hx => by simpa [mem_closedBall] using hx.2

theorem closure_shellD_compact : IsCompact (closure (shellD : Set X)) := by
  apply (isCompact_closedBall (0 : X) 6).of_isClosed_subset isClosed_closure
  exact fun _ hx => by simpa [mem_closedBall] using (closure_shellD_bound hx).2

structure ShellCutoff where
  toFun : X → ℝ
  smooth : ContDiff ℝ ∞ toFun
  compact : HasCompactSupport toFun
  support : tsupport toFun ⊆ (shellG : Set X)
  range : ∀ x, toFun x ∈ Icc (0 : ℝ) 1
  radial : ∀ x y, ‖x‖ = ‖y‖ → toFun x = toFun y
  plateau : ∀ᶠ x in 𝓝ˢ (closure (shellD : Set X)), toFun x = 1

theorem exists_shellCutoff : Nonempty ShellCutoff := by
  obtain ⟨η, hs, hc, hts, hr, hrad, hpl⟩ := Weighted.annular_cutoff
    (a₀ := 1 / 3) (a := 5 / 12) (b := 6) (b₀ := 8) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 0
  simp only [sub_zero] at hts hrad hpl
  exact ⟨⟨η, hs, hc, hts, hr, hrad, hpl.filter_mono (nhdsSet_mono closure_shellD_bound)⟩⟩

/-- This witness does not depend on the input scale or data. -/
def κ : ShellCutoff := Classical.choice exists_shellCutoff

end Curvature.Extension.Classical
