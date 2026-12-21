import Curvature.DivCurl.Recovery.Commute.Ordered

/-!
# Ordered Leibniz rule

In `st:a21-intrinsic-recovery:bounds`, distribute the derivative directions
from the inside out, preserving their order on each factor. Each direction
gives two choices. No derivative symmetries are needed.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.Recovery.Commute
open Harmonic (X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    (A B : List Spatial → Based M → ℝ)

private def distribute : List Spatial → List Spatial → List Spatial → Based M → ℝ
  | [], P, Q, x => A P x * B Q x
  | a::L, P, Q, x => distribute L (a::P) Q x + distribute L P (a::Q) x

def prod (L : List Spatial) : Based M → ℝ := distribute A B L.reverse [] []

theorem prod_nil (x : Based M) : prod A B [] x = A [] x * B [] x := rfl

theorem abs_prod_le (x : Based M) (L : List Spatial) {C : ℝ}
    (h : ∀ P Q : List Spatial, P.length + Q.length = L.length → |A P x| * |B Q x| ≤ C) :
    |prod A B L x| ≤ 2 ^ L.length * C := by
  have hd (R P Q : List Spatial) (he : R.length + P.length + Q.length = L.length) :
      |distribute A B R P Q x| ≤ 2 ^ R.length * C := by
    induction R generalizing P Q with
    | nil =>
      simp only [distribute,abs_mul,List.length_nil,pow_zero,one_mul]
      exact h P Q (by simpa using he)
    | cons a R ih =>
      rw [distribute,List.length_cons,pow_succ]
      simp only [List.length_cons] at he
      refine (abs_add_le _ _).trans ((add_le_add (ih (a::P) Q ?_) (ih P (a::Q) ?_)).trans_eq ?_)
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · ring
  simpa only [prod,List.length_reverse] using hd L.reverse [] [] (by simp)

variable [IsManifold 𝓘(ℝ, X) ∞ M] {g : BilinearField 𝓘(ℝ, X) M} {hg : IsRiemannian 𝓘(ℝ, X) g}
    {A B}

theorem Ordered.prod (hA : Ordered hg A) (hB : Ordered hg B) :
    Ordered hg (Commute.prod A B) := by
  intro L x a γ hγ
  have hd (R P Q : List Spatial) :
      HasDerivAt (fun t => distribute A B R P Q (γ t))
        (distribute A B (R ++ [a]) P Q x) 0 := by
    induction R generalizing P Q with
    | nil =>
      simpa only [List.nil_append,distribute,hγ.start] using! (hA P x a γ hγ).mul (hB Q x a γ hγ)
    | cons b R ih =>
      exact (ih (b::P) Q).add (ih P (b::Q))
  simp only [Commute.prod,List.reverse_cons]
  exact hd _ _ _

end Curvature.DivCurl.Recovery.Commute
