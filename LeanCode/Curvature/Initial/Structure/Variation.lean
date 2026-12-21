import Curvature.Initial.Structure.Variation.Calculus
import Curvature.Initial.Structure.Variation.Mean

/-!
# Variation of the leaf Laplacian

Lemma 49.12 (`st:initial-angular:C-lemma`). The intrinsic Laplacian varies
on the leaf through the fixed ambient point. The ambient function and
its Hessian are independent of time.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Variation

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {J : Set ℝ} {u : M × ℝ → ℝ}
    {p : M} {t : ℝ} {f : M → ℝ}

local notation "I" => 𝓘(ℝ,V)
local notation "L" => 𝓘(ℝ,ℝ)

variable (D : Family g U J u)

def Family.B (f : M → ℝ) (p : M) := (g p).comp
  (D.metric.vectorDerivative (gradient I g f) p)

theorem Family.B_eq (ht : t ∈ J) (hp : p ∈ U) (hf : ContMDiffOn I L ∞ f U)
    (v w : TangentSpace I p) :
    D.B f p v w = Tensor.evaluate Fin.elim0 ![v,w] ((D.data ht).hessian f p) :=
  ((D.data ht).hessian_value hf hp v w).symm

theorem Family.symmetric (ht : t ∈ J) (hp : p ∈ U) (hf : ContMDiffOn I L ∞ f U)
    (v w : TangentSpace I p) : D.B f p v w = D.B f p w v := by
  rw [D.B_eq ht hp hf,D.B_eq ht hp hf]
  exact (D.data ht).hessian_symmetric hf hp _ _

theorem Family.frozen (ht : t ∈ J) (hp : p ∈ U) (hf : ContMDiffOn I L ∞ f U) :
    D.leaf hp f =ᶠ[𝓝 t] fun s => (D.data ht).laplace f p -
      D.B f p (N g u p s) (N g u p s) - D.H p s * mvfderiv I f p (N g u p s) := by
  filter_upwards [D.time.mem_nhds ht] with s hs
  rw [D.leaf_eq hs hp hf,D.B_eq hs hp hf]
  rfl

include D in
theorem Family.tangent (ht : t ∈ J) (hp : p ∈ U) :
    mvfderiv I (slice u t) p (deriv (N g u p) t) = 0 := by
  apply ((D.data ht).normal_iff hp _).mp
  exact unit_tangent (g p) (D.metric.symm p)
    ((D.normal_smooth hp ht).differentiableAt (by simp))
    ((D.time.eventually_mem ht).mono fun _ hs => (D.data hs).unit hp)

theorem Family.first_variation (ht : t ∈ J) (hp : p ∈ U) (hf : ContMDiffOn I L ∞ f U) :
    let W := deriv (N g u p) t
    let H₁ := deriv (D.H p) t
    deriv (D.leaf hp f) t =
      -2 * D.B f p (N g u p t) W - H₁ * normalAction g (slice u t) f p -
        D.H p t * mvfderiv I f p W :=
  first _ (D.symmetric ht hp hf) _ _ (D.frozen ht hp hf)
    ((D.normal_smooth hp ht).differentiableAt (by simp))
    ((D.mean_smooth hp ht).differentiableAt (by simp))

theorem Family.second_variation (ht : t ∈ J) (hp : p ∈ U) (hf : ContMDiffOn I L ∞ f U) :
    let W := deriv (N g u p) t
    let Z := deriv (deriv (N g u p)) t
    let H₁ := deriv (D.H p) t
    let H₂ := deriv (deriv (D.H p)) t
    deriv (deriv (D.leaf hp f)) t =
      -2 * D.B f p W W - 2 * D.B f p (N g u p t) Z -
        H₂ * normalAction g (slice u t) f p - 2 * H₁ * mvfderiv I f p W -
        D.H p t * mvfderiv I f p Z :=
  second _ (D.symmetric ht hp hf) _ _ (D.frozen ht hp hf)
    (D.normal_smooth hp ht) (D.mean_smooth hp ht)

theorem Family.first_expanded (ht : t ∈ J) (hp : p ∈ U) (hf : ContMDiffOn I L ∞ f U) :
    let W := deriv (N g u p) t
    let H₁ := deriv (D.H p) t
    deriv (D.leaf hp f) t =
      -2 * mvfderiv I (normalAction g (slice u t) f) p W +
        2 * (D.data ht).theta p W (dP g (slice u t) f p) -
        H₁ * normalAction g (slice u t) f p - D.H p t * mvfderiv I f p W := by
  dsimp only
  rw [D.first_variation ht hp hf,D.B_eq ht hp hf]
  change -2 * Tensor.evaluate Fin.elim0 ![normal g (slice u t) p,deriv (N g u p) t]
    ((D.data ht).hessian f p) - _ - _ = _
  rw [(D.data ht).hessian_mixed hf hp (D.tangent ht hp)]
  ring

end Curvature.Initial.LocalLevels.Variation
