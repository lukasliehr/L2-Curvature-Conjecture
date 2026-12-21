import Curvature.Hilbert.CovariantProducts.Binomial
import Curvature.Geometry.Bochner.Norm

/-!
# Distributing covariant derivatives across two factors

Lemma `st:fm006-2:covariant-products`. The output is indexed by
all subsets of the ordered derivative slots. `Cross.ofPermutations`
accommodates every list of disjoint pairs, including the empty
list. In the full contraction the output is a scalar.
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
variable {P : Field X M 0 r} {Q : Field X M 0 s} (hP : Reg P univ) (hQ : Reg Q univ)
    {d a b : ℕ}

theorem covariant_products (c : Cross r s t d a b) (m : ℕ) :
    hg.covJets (c.op.regular hg hP hQ).coarea m =
      ∑ J : Finset (Fin m), (split c.op J).term hg hP hQ ∧
    (∀ J : Finset (Fin m), (split c.op J).l = J.card ∧ (split c.op J).k = m - J.card) ∧
    ∀ x : M, length hg (c.op.regular hg hP hQ) m x ≤
      ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) *
        (length hg hP i x * length hg hQ (m-i) x) :=
  ⟨expansion hg hP hQ c.op m,fun J => ⟨split_left _ J,split_right _ J⟩,
    binomial hg hP hQ c m⟩

theorem full_field (P Q : Field X M 0 r) :
    (Cross.full r).op.field hg P Q =
      scalar X (fun x => metricPair (hg.flat x) 0 r (P x) (Q x)) := by
  funext x
  letI := tangent_finite I x
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  apply (scalarEquiv _).injective
  rw [scalar,LinearEquiv.apply_symm_apply]
  exact full_pair (hg.flat x) (hg.symm x) e.val (fun i j => e.property i j) _ _

theorem square_field (P : Field X M 0 r) :
    (Cross.full r).op.field hg P P = scalar X (fun x => hg.tensorNorm (P x) ^ 2) := by
  rw [full_field]
  exact congrArg (scalar X) (funext fun x => (Bochner.tensorNorm_sq hg (P x)).symm)

theorem scalar_field (f g : M → ℝ) :
    (Cross.full 0).op.field hg (scalar X f) (scalar X g) = scalar X (fun x => f x * g x) := by
  rw [full_field]
  apply congrArg (scalar X)
  funext x
  rw [metricPair_scalar,scalar,scalar,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem length_congr {F G : Field X M 0 r} {hF : Reg F univ} {hG : Reg G univ}
    (h : F = G) (m : ℕ) (x : M) : length hg hF m x = length hg hG m x := by
  subst G
  rfl

theorem square_bound (m : ℕ) (x : M)
    (h : Reg (scalar X (fun p => hg.tensorNorm (P p) ^ 2)) univ) :
    length hg h m x ≤ ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) *
      (length hg hP i x * length hg hP (m-i) x) :=
  (length_congr hg (square_field hg P).symm m x).trans_le
    (binomial hg hP hP (Cross.full r) m x)

theorem scalar_bound {u v : M → ℝ} (hu : Reg (scalar X u) univ) (hv : Reg (scalar X v) univ)
    (h : Reg (scalar X (fun p => u p * v p)) univ) (m : ℕ) (x : M) :
    length hg h m x ≤ ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) *
      (length hg hu i x * length hg hv (m-i) x) :=
  (length_congr hg (scalar_field hg u v).symm m x).trans_le
    (binomial hg hu hv (Cross.full 0) m x)

end CovariantProducts
end Curvature.Hilbert
