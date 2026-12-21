import Curvature.Initial.Structure.Sources.Trace
import Curvature.Initial.Structure.Sources.Symmetry

/-!
# Local sources for the normal lapse equation

Definition `st:x3-067:lapse-sources`. To differentiate the intrinsic
Laplacian in the normal direction, evaluate it on the moving leaf
through each point of the open set. Its value off that set is immaterial.
All tensor pairings involving the extended second form use the ambient
metric.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)
open Tensor.WeightedContractions
namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)


variable (k : BilinearField 𝓘(ℝ,V) M)

def lapseGradient (g : BilinearField I M) (u : M → ℝ) : TangentField V M :=
  dP g u (lapse g u)

theorem lapseGradient_eq (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    D.incl s x (D.grad s (lapse g u ∘ Subtype.val) x) = lapseGradient g u x.val :=
  D.grad_eq_proj s D.smooth_lapse x

open scoped Classical in
/-- Scalar Laplacian evaluated on each point's own level. -/
def levelLaplace (f : M → ℝ) (p : M) : ℝ :=
  if hp : p ∈ U then D.leafLaplace (u p) f ⟨p,hp,rfl⟩ else 0

theorem levelLaplace_eq (s : ℝ) (f : M → ℝ) (x : level U u s) :
    D.levelLaplace f x.val = D.leafLaplace s f x := by
  obtain ⟨p,hp,rfl⟩ := x
  exact dif_pos hp

def commutator (p : M) : ℝ :=
  normalAction g u (fun r => (lapse g u r)⁻¹ * D.levelLaplace (lapse g u) r) p -
    (lapse g u p)⁻¹ * D.levelLaplace (q g u) p

theorem commutator_eq (s : ℝ) (x : level U u s) :
    D.commutator x.val =
      normalAction g u (fun r => (lapse g u r)⁻¹ * D.levelLaplace (lapse g u) r) x.val -
        (lapse g u x.val)⁻¹ * D.leafLaplace s (q g u) x := by
  rw [commutator, D.levelLaplace_eq s _ x]

def thetaNormalPair (p : M) : ℝ :=
  Tensor.metricPair (D.metric.flat p) 0 2 (Tensor.ofFormField D.theta p)
    (Tensor.covAlong (finBasis ℝ V) D.metric.toSmoothMetric (normal g u)
      (Tensor.ofFormField D.theta) p)

theorem thetaNormalPair_frame (p : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℝ (TangentSpace I p)) (he : Observer.OrthoFrame (g p).toBilinForm e) :
    D.thetaNormalPair p = ∑ i, ∑ j, D.theta p (e i) (e j) * D.normalTheta p (e i) (e j) := by
  letI := tangent_finite I p
  have H (i j) : D.metric.flat p (e i) (e j) = if i = j then 1 else 0 := he i j
  rw [thetaNormalPair, Tensor.metricPair_ortho H, Bochner.sum_rank_two]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hw : e ∘ ![i,j] = ![e i,e j] := by funext l; fin_cases l <;> rfl
  rw [Tensor.components_eq_evaluate, Tensor.ofFormField, Tensor.ofBilinear_apply,
    Tensor.components_eq_evaluate, hw, D.normalTheta_cov,
    Subsingleton.elim (e.dualBasis ∘ Fin.elim0) Fin.elim0]
  rfl

/-- Differentiated constraints. -/
def FD (p : M) : ℝ :=
  normalAction g u (fun r => D.divK k r (normal g u r)) p +
    (1 / 2 : ℝ) * normalAction g u (D.energy k) p

/-- The remaining scalar source, including the lapse commutator. -/
def h₁ (p : M) : ℝ :=
  D.commutator p + 2 * D.thetaNormalPair p +
    2 * normalAction g u (fun r => k r (D.alpha r) (normal g u r)) p +
    D.residual k p (normal g u p) + D.sourceC k (normal g u) p - D.divK k p (D.alpha p)

end Data
end Curvature.Initial.LocalLevels
