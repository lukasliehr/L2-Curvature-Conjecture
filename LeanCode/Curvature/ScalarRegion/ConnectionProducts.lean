import Curvature.ScalarRegion.ConnectionProducts.Units
import Curvature.ScalarRegion.ConnectionProducts.Wave

/-!
# Connection terms in the traced Hessian

Lemma 124.8 (`st:fm187-1:connection-products`). Take the actual
frame components of a smooth mixed tensor on the given relatively
open neighbourhood. Each represented potential entry has its own
label space and phase interval. The constants for all entries use a
single total budget and a common upper bound for projected flux.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Real Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ScalarRegion.ConnectionProducts
open Tensor Cap
open Connection (Setting Mat sign D)
open Cartan (ReferenceSlab PhaseFamily Potential Coefficients)
open Regional.Contraction (entryField mixedError spatialEnergy projectedFlux)
open Temporal (Leaf)
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {C : Setting I g t}
    {r s : ℕ} {Z : Ambient I M r s} {O K : Set M}
    {J : Time.Domain} {a : J} {b : ℝ}
    [∀ u : J, ChartedSpace X (Leaf J t u)] [∀ u : J, IsManifold S ∞ (Leaf J t u)]
    {Φ : ℝ × Leaf J t a → M} {h : ReferenceSlab C J a b Φ}

theorem connection_products (h : ReferenceSlab C J a b Φ) (b₀ : Basis Slot ℝ E)
    (ho : IsOpen O) (hz : Cartan.TensorSmoothOn I b₀ Z O) {p : M} (hp : p ∈ O) :
    √(Connection.squares (C.S p)) ≤ spatialSquare C p / 2 ∧
    tensorBox C b₀ Z p - scalarBox C Z p =
      2 • spatialProduct C Z p -
      2 • curvatureAction (C.A 0 p) (dz C 0 Z p) -
      curvatureAction (Connection.matrix C.T (C.A 0) p) (array C Z p) +
      curvatureAction (C.Pi p) (array C Z p) +
      (∑ i : Spatial, curvatureAction (C.A i.succ p)
        (curvatureAction (C.A i.succ p) (array C Z p))) -
      curvatureAction (C.A 0 p) (curvatureAction (C.A 0 p) (array C Z p)) :=
  ⟨S_bound C p h.coulomb (C.vacuum_momentum h.vacuum),traced_hessian C b₀ ho hz hp⟩

end

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {C : Setting I g t}
    {r s : ℕ} {Z : Ambient I M r s} {O K : Set M}
    {J : Time.Domain} {a : J} {b : ℝ}
    [∀ u : J, ChartedSpace X (Leaf J t u)] [∀ u : J, IsManifold S ∞ (Leaf J t u)]
    {Φ : ℝ × Leaf J t a → M} {h : ReferenceSlab C J a b Φ}

def componentsOf (C : Setting I g t) (Z : Ambient I M r s)
    (J : (Fin r → Slot) × (Fin s → Slot)) (p : M) := array C Z p J.1 J.2

theorem smooth_components (C : Setting I g t) (e : Basis Slot ℝ E)
    (hz : Cartan.TensorSmoothOn I e Z O) (ho : IsOpen O) (hs : K ⊆ O) :
    SmoothNear I K (componentsOf C Z) :=
  ⟨O,ho,hs,fun i _ hp q hq => scalar_rep C e hz hp q hq i.1 i.2⟩

theorem entry_norm (C : Setting I g t) (Z : Ambient I M r s) (a b : Slot) (p : M) :
    ‖productEntry (fun i : Spatial => C.A i.succ p) (fun i => dz C i.succ Z p) a b‖ =
      ‖entryField C a b (componentsOf C Z) p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
  rw [productEntry,Matrix.sum_apply,entryField,Regional.Contraction.pair_apply]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)

theorem spatial_estimate (b₀ : Basis Slot ℝ E)
    (hz : Cartan.TensorSmoothOn I b₀ Z O) (ho : IsOpen O) (hk : IsCompact K) (hs : K ⊆ O)
    (B : Potential I M) {C₀ : ℝ} {Γ : Slot → Slot → Spatial → Type*}
    [∀ i j k, MeasurableSpace (Γ i j k)] {ν : ∀ i j k, Measure (Γ i j k)}
    (P : ∀ i j k, PhaseFamily h C₀ (ν i j k)) (c : ∀ i j k, Coefficients (ν i j k))
    (hr : ∀ i j k, (P i j k).Represents e (c i j k) J.carrier (fun y => B.B k y i j))
    {H₁ N E₁ F : ℝ≥0∞}
    (hb : (∑ i, ∑ j, ∑ k, (c i j k).budget) ≤ H₁) (hn : mixedError h B ≤ N)
    (he : spatialEnergy h K (componentsOf C Z) ≤ E₁)
    (hf : ∀ i j k, projectedFlux (P i j k) K (componentsOf C Z) ≤ F) :
    eLpNorm (fun x => ‖spatialProduct C Z x‖) 2 ((h.spacetime e).restrict K) ≤
      16 * ((r+s : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (2*√2*π) * ENNReal.ofReal (√C₀) * H₁ * F + N * E₁) := by
  have hh := smooth_components C b₀ hz ho hs
  have hm (i j) : ContinuousOn (entryField C i j (componentsOf C Z)) K :=
    Regional.Contraction.pair_continuous C hh (x := fun p k => C.A k.succ p i j)
      (fun k => (C.smooth_A k.succ i j).mdifferentiable.continuous.continuousOn)
  refine product_bound (fun p i => C.A i.succ p) (fun p i => dz C i.succ Z p)
    (fun i j => entryField C i j (componentsOf C Z)) (entry_norm C Z)
    (fun i j => (hm i j).aestronglyMeasurable hk.measurableSet) ?_
  intro i j
  have h₁ : ∑ k, (c i j k).budget ≤ H₁ := by
    refine le_trans ?_ hb
    exact (Finset.single_le_sum (f := fun j => ∑ k, (c i j k).budget)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, (c i j k).budget)
          (fun _ _ => zero_le) (Finset.mem_univ i))
  exact Regional.Contraction.entry e B (P i j) (c i j) i j (hr i j) hk hh h₁ hn he (hf i j)

end Curvature.ScalarRegion.ConnectionProducts
