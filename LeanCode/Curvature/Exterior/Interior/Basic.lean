import Curvature.Analysis.RadialCutoff
import Curvature.Einstein.Basic

/-!
# Interior graph estimates on concentric balls

For `st:fd094-1:schauder-step` use the full ordered Hessian. The
localized first derivative has one factor of the cutoff, while the
Hessian has two. When using the real quantities below we establish
finiteness from the hypotheses or compact support.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Interior

open Extension.Ball.Density (D₁ D₂)
open Einstein (Mat)

abbrev Space := Sobolev.Domain 3

def O (s : ℝ) := ball (0:Space) s
def μ (s : ℝ) := volume.restrict (O s)
def χ (r s : ℝ) := RadialCutoff.η (0:Space) r s

def X (r s p : ℝ) (u : Space → ℝ) :=
  (eLpNorm (fun x => χ r s x ^ 2 • D₂ u x) (ENNReal.ofReal p) (μ s)).toReal

def Y (r s p : ℝ) (u : Space → ℝ) :=
  (eLpNorm (fun x => χ r s x • D₁ u x) (ENNReal.ofReal p) (μ s)).toReal

def U (s p : ℝ) (u : Space → ℝ) := (eLpNorm u (ENNReal.ofReal p) (μ s)).toReal

def J (A : Space → Mat 3) (B : Space → Space) (u : Space → ℝ) (x : Space) :=
  (∑ i, ∑ j, A x i j * D₂ u x i j) + ⟪B x, D₁ u x⟫

def W (s p : ℝ) (A : Space → Mat 3) (B : Space → Space) (u : Space → ℝ) :=
  U s p (J A B u) + U s p u

end Curvature.Exterior.Interior
