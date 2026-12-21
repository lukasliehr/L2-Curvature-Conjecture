import Curvature.Hilbert.CovariantProducts.Expansion
import Curvature.Hilbert.CovariantProducts.Bound

/-!
# Binomial estimate for the contracted product rule

In `st:fm006-2:covariant-products`, sum the norm-one estimates
over subsets and group them by the number of derivatives on
the first argument.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Tensor
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s t : ℕ}
local notation "b₀" => Initial.basis
local notation "Reg" => Tensor.RegularOn b₀ ∞
local notation "D" => Tensor.covariantDerivative b₀ hg.toSmoothMetric
namespace CovariantProducts
open Commuted (Op)
variable {P : Field X M 0 r} {Q : Field X M 0 s}
    (hP : Reg P univ) (hQ : Reg Q univ) {a b d : ℕ}

def length (m : ℕ) (x : M) := hg.tensorNorm (hg.covJets hP.coarea m x)

theorem split_bound (c : Cross r s t d a b) {m : ℕ} (J : Finset (Fin m)) (x : M) :
    hg.tensorNorm ((split c.op J).term hg hP hQ x) ≤
      length hg hP J.card x * length hg hQ (m-J.card) x := by
  letI := tangent_finite I x
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have hh := c.split_contractive (hg.flat x) (hg.symm x) e.val (fun i j => e.property i j) J
  rw [← split_right c.op J,← split_left c.op J]
  exact hh _ _

theorem binomial (c : Cross r s t d a b) (m : ℕ) (x : M) :
    length hg (c.op.regular hg hP hQ) m x ≤
      ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) *
        (length hg hP i x * length hg hQ (m-i) x) := by
  letI := tangent_finite I x
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  rw [length,expansion,Finset.sum_apply,← count_subsets m
    (fun i => length hg hP i x * length hg hQ (m-i) x)]
  exact (norm_sum (hg.flat x) e.val (fun i j => e.property i j) _
    (fun J => (split c.op J).term hg hP hQ x)).trans
      (Finset.sum_le_sum fun J _ => split_bound hg hP hQ c J x)

end CovariantProducts
end Curvature.Hilbert
