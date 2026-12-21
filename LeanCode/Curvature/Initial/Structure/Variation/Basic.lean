import Curvature.Initial.Structure.Hessian

/-!
# Time-dependent regular level data

Lemma 49.12 (`st:initial-angular:C-lemma`). Only values in the
open time set enter the derivatives at an interior time.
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

/-- Use the model norm for single-fiber time derivatives. -/
scoped instance fiberNorm (p : M) : NormedAddCommGroup (TangentSpace I p) :=
  inferInstanceAs (NormedAddCommGroup V)

scoped instance fiberSpace (p : M) : NormedSpace ℝ (TangentSpace I p) :=
  inferInstanceAs (NormedSpace ℝ V)

def slice (u : M × ℝ → ℝ) (t : ℝ) (x : M) := u (x,t)

structure Family (g : BilinearField I M) (U : Set M) (J : Set ℝ) (u : M × ℝ → ℝ) : Prop where
  dim : finrank ℝ V = 3
  metric : IsRiemannian I g
  spatial : IsOpen U
  time : IsOpen J
  smooth : ContMDiffOn (ModelWithCorners.prod I L) L ∞ u (U ×ˢ J)
  regular : ∀ t ∈ J, ∀ p ∈ U, mvfderiv I (slice u t) p ≠ 0

variable (D : Family g U J u)

omit [IsManifold 𝓘(ℝ,V) ∞ M] in
include D in
theorem Family.data (ht : t ∈ J) : Data g U (slice u t) := by
  refine ⟨D.dim,D.metric,D.spatial,?_,D.regular t ht⟩
  have hc : ContMDiff I (ModelWithCorners.prod I L) ∞ (fun x : M => (x,t)) :=
    contMDiff_id.prodMk contMDiff_const
  exact D.smooth.comp hc.contMDiffOn fun x hx => ⟨hx,ht⟩

def N (g : BilinearField I M) (u : M × ℝ → ℝ) (p : M) (t : ℝ) :=
  normal g (slice u t) p

def Family.H (p : M) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ J then (D.data ht).mean p else 0

def Family.leaf (hp : p ∈ U) (f : M → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ J then
    (D.data ht).leafLaplace (slice u t p) f ⟨p,hp,rfl⟩ else 0

theorem Family.H_eq (ht : t ∈ J) (p : M) : D.H p t = (D.data ht).mean p := by
  rw [H,dif_pos ht]

theorem Family.leaf_eq (ht : t ∈ J) (hp : p ∈ U) (hf : ContMDiffOn I L ∞ f U) :
    D.leaf hp f t = (D.data ht).laplace f p -
      Tensor.evaluate Fin.elim0 ![N g u p t,N g u p t] ((D.data ht).hessian f p) -
      D.H p t * mvfderiv I f p (N g u p t) := by
  rw [leaf,dif_pos ht,D.H_eq ht]
  exact (D.data ht).leaf_laplace _ hf _

end Curvature.Initial.LocalLevels.Variation
