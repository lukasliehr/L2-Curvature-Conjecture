import Curvature.Geometry.Optical.Cometric
import Curvature.Geometry.Optical.Derivative
import Curvature.Geometry.Optical.Leaf
import Curvature.Geometry.Optical.Second

/-!
# Optical function, screen and screen derivative

Definition 10.57 (st:geometry:optical-def). The forms θ, χ and α below
are their canonical projected extensions. In particular both free
arguments of χ are projected. The derivative in the generator direction
uses the full spacetime vector L in the first covariant slot.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ}
    {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

def theta : Tensor.Field (ℝ × E) (I × M) 0 2 := f.screen.second f.N
def chi : Tensor.Field (ℝ × E) (I × M) 0 2 := f.screen.second f.L
def alpha : Tensor.Field (ℝ × E) (I × M) 0 2 := f.screen.tidal f.L
def tau := f.screen.trace f.chi
def chiHat := f.screen.traceFree f.chi
def chiSquare := f.screen.secondSquare f.L

theorem theta_apply (hp : p ∈ U) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.theta p) x y =
      a.h p.1 p.2 ((a.riemannian p.1 p.1.property).toSmoothMetric.vectorDerivative
        (f.leafN p.1) p.2 (x.val : ℝ × E).2) (y.val : ℝ × E).2 := by
  letI := tangent_finite A p
  have he (v : (f.screen.fibre p).plane) : v.val = ((0:ℝ),(v.val : ℝ × E).2) :=
    Prod.ext ((horizontal_iff a p v.val).mp v.property.1) rfl
  rw [theta, f.screen.second_apply, Screen.proj_eq _ x.property, Screen.proj_eq _ y.property]
  have H := f.derivative_leaf hp (x.val : ℝ × E).2 (y.val : ℝ × E).2
  rw [← he x, ← he y] at H
  exact H

theorem chi_apply (p : I × M) (x y : TangentSpace A p) :
    letI := tangent_finite A p
    bilinear (f.chi p) x y = a.metric p (a.smooth.vectorDerivative f.L p
      ((f.screen.fibre p).proj x)) ((f.screen.fibre p).proj y) :=
  f.screen.second_apply _ _ _ _

theorem alpha_apply (p : I × M) (x y : TangentSpace A p) :
    letI := tangent_finite A p
    bilinear (f.alpha p) x y = a.smooth.four p (f.L p) ((f.screen.fibre p).proj x)
      (f.L p) ((f.screen.fibre p).proj y) :=
  f.screen.tidal_apply _ _ _ _

variable (b₀ : Basis ι ℝ (ℝ × E))

theorem isForm_theta : f.screen.IsForm b₀ f.theta := f.screen.isForm_second b₀ f.smooth_N

theorem isForm_chi : f.screen.IsForm b₀ f.chi := f.screen.isForm_second b₀ f.smooth_L

theorem isForm_alpha : f.screen.IsForm b₀ f.alpha := f.screen.isForm_tidal b₀ f.smooth_L

theorem isForm_chiHat : f.screen.IsForm b₀ f.chiHat :=
  f.screen.isForm_traceFree (f.isForm_chi b₀).1

theorem isForm_chiSquare : f.screen.IsForm b₀ f.chiSquare :=
  f.screen.isForm_secondSquare b₀ f.smooth_L

theorem smooth_tau : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ f.tau U :=
  f.screen.smooth_trace (f.isForm_chi (finBasis ℝ _)).1

theorem smooth_chi_normSq : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ (f.screen.normSq f.chi) U :=
  f.screen.smooth_pairing (f.isForm_chi (finBasis ℝ _)).1 (f.isForm_chi (finBasis ℝ _)).1

/-- All repeated contractions use the same frame and the same optical phase. -/
theorem screen_sums (hp : p ∈ U) {e : Basis ι ℝ (f.screen.fibre p).plane}
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e) :
    letI := tangent_finite A p
    (f.tau p = ∑ i, bilinear (f.chi p) (e i) (e i)) ∧
    (∀ x y : (f.screen.fibre p).plane, bilinear (f.chiSquare p) x y =
      ∑ i, bilinear (f.chi p) x (e i) * bilinear (f.chi p) (e i) y) ∧
    (f.screen.normSq f.chi p = ∑ i, ∑ j, (bilinear (f.chi p) (e i) (e j)) ^ 2) := by
  letI := tangent_finite A p
  have h := f.screen.validAt hp
  exact ⟨h.trace_sum he _, h.square_sum he _, h.normSq_sum he _⟩

end Curvature.Optical.Phase
