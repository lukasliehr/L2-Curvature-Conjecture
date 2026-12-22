import Curvature.Strategy.Norms
import Curvature.Green.Weak.Basic
import Curvature.Green.Conventions.Test

/-!
# The leafwise inverse Laplacian and the potential

Item (N4) of `st:strategyoftheproof:setting`. On a leaf, `(-Δ)⁻¹ f` is the unique class in
`L⁶` whose weak differential lies in `L²` and which solves the weak equation against all
compact smooth tests. It is a relation, so it asserts existence and uniqueness wherever it
is used. The potential applies it to the entries of the curl of the spatial connection.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open Harmonic (X volumeMeasure)

local notation "S₃" => 𝓘(ℝ,X)
local notation "A₄" => 𝓡∂ 4

section Leaf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    [T2Space N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    {h : BilinearField 𝓘(ℝ,X) N}

/-- A function in `L⁶` with weak differential in `L²` and `∫ ⟨du,dv⟩ = f v` for all tests. -/
structure WeakPoisson (hh : IsRiemannian 𝓘(ℝ,X) h) (f : (N → ℝ) → ℝ) (u : N → ℝ) : Prop where
  six : MemLp u 6 (volumeMeasure hh)
  equation : ∃ q : Green.Covector N, Green.WeakDifferential hh univ u q ∧
    MemLp (Green.covectorLength h q) 2 (volumeMeasure hh) ∧
    ∀ v : N → ℝ, Green.Test univ ∞ v →
      ∫ x, Green.pair h q (mvfderiv S₃ v) x ∂volumeMeasure hh = f v

/-- `u = (-Δ)⁻¹ f`: the weak solution exists and is the only one almost everywhere. -/
structure IsInverse (hh : IsRiemannian 𝓘(ℝ,X) h) (f : (N → ℝ) → ℝ) (u : N → ℝ) : Prop where
  solution : WeakPoisson hh f u
  unique : ∀ w, WeakPoisson hh f w → w =ᵐ[volumeMeasure hh] u

omit [T2Space N] in
theorem IsInverse.ae_eq {hh : IsRiemannian 𝓘(ℝ,X) h} {f : (N → ℝ) → ℝ} {u w : N → ℝ}
    (hu : IsInverse hh f u) (hw : IsInverse hh f w) : w =ᵐ[volumeMeasure hh] u :=
  hu.unique w hw.solution

/-- The distribution of a locally integrable function. -/
def pairing (hh : IsRiemannian 𝓘(ℝ,X) h) (f : N → ℝ) (v : N → ℝ) : ℝ :=
  ∫ x, f x * v x ∂volumeMeasure hh

end Leaf

namespace Slab

universe u
variable (S : Slab.{u})

/-- The curl of a triple of scalar functions. -/
def curl (W : Fin 3 → S.M → ℝ) (i : Fin 3) (p : S.M) : ℝ :=
  ∑ j, ∑ l, WeylArray.epsilon i j l * S.d j.succ (W l) p

/-- The entries of the curl of the spatial connection, in the lowered slots. -/
def curlA (a : Fin 3 × Pair) : S.M → ℝ := S.curl (fun l => S.A (l,a.2)) a.1

theorem curlA_smooth (a : Fin 3 × Pair) : SmoothScalar A₄ (S.curlA a) := by
  have h (j l : Fin 3) : SmoothScalar A₄ (fun p => WeylArray.epsilon a.1 j l * S.d j.succ (S.A (l,a.2)) p) :=
    (SmoothScalar.constant _).mul (d_smooth (S.conn_smooth _ _ _) _)
  exact SmoothScalar.sum Finset.univ fun j => SmoothScalar.sum Finset.univ fun l => h j l

/-- `B` represents the potential `(-Δ)⁻¹ (curl A)` on all leaves with times in `I`. -/
def IsPotential (I : Set ℝ) (B : Fin 3 × Pair → S.M → ℝ) : Prop :=
  ∀ s : S.J, s.val ∈ I → ∀ a, IsInverse (S.riemannian s)
    (pairing (S.riemannian s) fun z => S.curlA a z.val) fun z => B a z.val

theorem IsPotential.mono {S : Slab.{u}} {I I' : Set ℝ} (h : I ⊆ I')
    {B : Fin 3 × Pair → S.M → ℝ} (hB : S.IsPotential I' B) : S.IsPotential I B :=
  fun s hs => hB s (h hs)

/-- The skew matrix with the given independent entries. -/
def skew (U : Pair → ℝ) (α β : Fin 4) : ℝ :=
  if h : α < β then U ⟨(α,β),h⟩ else if h : β < α then -U ⟨(β,α),h⟩ else 0

theorem skew_symm (U : Pair → ℝ) (α β : Fin 4) : skew U α β = -skew U β α := by
  unfold skew
  rcases lt_trichotomy α β with h | rfl | h
  · rw [dif_pos h,dif_neg h.not_gt,dif_pos h,neg_neg]
  · simp
  · rw [dif_neg h.not_gt,dif_pos h,dif_pos h]

/-- The connection matrices are recovered from their independent entries. -/
theorem conn_eq_skew (μ α β : Fin 4) (p : S.M) :
    S.conn μ α β p = skew (fun a => S.conn μ a.val.1 a.val.2 p) α β := by
  unfold skew
  rcases lt_trichotomy α β with h | rfl | h
  · rw [dif_pos h]
  · simp [S.conn_diag]
  · rw [dif_neg h.not_gt,dif_pos h,S.conn_skew]

end Slab
end Curvature.Strategy
