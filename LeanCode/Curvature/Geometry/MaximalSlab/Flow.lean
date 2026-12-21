import Curvature.Geometry.MaximalSlab.Space
import Curvature.Geometry.NormalProduct

/-!
# Flow between arbitrary full clock fibres

The normal-product lemma applies after the Cauchy test is written in
physical time. Its orbit uniqueness identifies every solution supplied
by the maximal slab with this one flow, including at the two caps.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Orbit)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

variable [T2Space M]

def path (p : M) : ℝ → M := h.space.trajectory h.clock h.cauchy_time p

def flow (s r : J) : Leaf J t s ≃ₘ^∞⟮S,S⟯ Leaf J t r :=
  h.space.transport h.clock h.cauchy_time s r

theorem path_orbit (p : M) : Orbit A g t J.carrier (h.path p) :=
  h.space.trajectory_orbit h.clock h.cauchy_time p

theorem path_initial (p : M) : h.path p (t p) = p :=
  h.space.trajectory_initial h.clock h.cauchy_time p

theorem path_unique {γ : ℝ → M} {p : M} (hγ : Orbit A g t J.carrier γ)
    (hp : γ (t p) = p) : EqOn (h.path p) γ J.carrier :=
  h.space.trajectory_unique h.clock h.cauchy_time hγ hp

theorem flow_apply (s r : J) (p : Leaf J t s) :
    (h.flow s r p).val = h.path p.val r.val := rfl

theorem flow_unique (s : J) (p : Leaf J t s) {γ : ℝ → M} (hp : γ s = p.val)
    (hc : ContMDiffOn R A 1 γ J.carrier)
    (hv : ∀ u ∈ J.carrier, mfderivWithin R A γ J.carrier u (1:ℝ) = normalVelocity A g t (γ u))
    (r : J) : (h.flow s r p).val = γ r := by
  have H := h.curve_level hc hv s.property ((congrArg t hp).trans p.property)
  exact h.path_unique H ((congrArg γ p.property).trans hp) r.property

theorem flow_self (s : J) (p : Leaf J t s) : h.flow s s p = p :=
  h.space.evaluate_self h.clock h.cauchy_time s p

theorem flow_trans (s r u : J) (p : Leaf J t s) : h.flow r u (h.flow s r p) = h.flow s u p :=
  h.space.evaluate_rebase h.clock h.cauchy_time u p.val r.property

theorem flow_formula (s₀ s r : J) (p : Leaf J t s) :
    h.flow s r p = h.flow s₀ r ((h.flow s₀ s).symm p) :=
  (h.flow_trans s s₀ r p).symm

def product (s : J) (z : ℝ × Leaf J t s) : M := h.path z.2.val z.1

theorem product_result (s : J) :
    Temporal.ProductConclusion A g J t s (inclusion J t s) (h.product s) :=
  h.space.leaf_product h.clock h.cauchy_time s

theorem parametrization (s : J) : Temporal.Parametrization A g J t (h.product s) :=
  (h.product_result s).1

theorem product_inverse (s : J) (p : M) :
    (h.parametrization s).homeo.symm p =
      (⟨t p,h.values p⟩,h.space.evaluate h.clock h.cauchy_time s p) := by
  apply (h.parametrization s).homeo.injective
  rw [Homeomorph.apply_symm_apply]
  exact ((h.space.trajectory_rebase h.clock h.cauchy_time p s.property (h.values p)).trans
    (h.path_initial p)).symm

end Curvature.MaximalSlab
