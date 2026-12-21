import Curvature.Green.Truncation.Bundle
import Curvature.Harmonic.CompactBalls

/-!
# Local bundle inequalities and controlled covers

For `st:higher-transfer:cover`, the scale, the two real constants and
all centres are fixed before the bundle and the section are chosen.
The model fibre, actual fibres, base and index type have independent
universes. Use completed extended norms and the literal pointwise
supremum in (C4).
-/

open Filter MeasureTheory Set Bundle FiberBundle Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Sequence
open Harmonic (X)

universe u v w k

local notation "I" => 𝓘(ℝ, X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type u} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M}

/-- (C3) and (C4) at a single centre, simultaneously for arbitrary
smooth finite-rank bundles, including rank zero. -/
def LocalBounds (hg : IsRiemannian I g) (r S : ℝ) (p : M) : Prop :=
  ∀ {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {V : M → Type w} [TopologicalSpace (TotalSpace B V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle B V] [VectorBundle ℝ B V]
    [ContMDiffVectorBundle ∞ B V I] [IsContMDiffRiemannianBundle I ∞ B V]
    (D : CovariantDerivative I B V), Current.SmoothConnection D → D.IsMetricCompatible →
    ∀ Z : ∀ x, V x, ContMDiff I ((I).prod 𝓘(ℝ,B)) 1 (T% Z) →
    let F := fun x => ‖Z x‖
    let dF := Green.derivativeLength hg D Z
    let U := hg.spatialBall p r
    let W := hg.spatialBall p (4*r)
    hg.scalarLp b₀ 6 U F ≤ ENNReal.ofReal S *
      (hg.scalarLp b₀ 2 W dF + ENNReal.ofReal r⁻¹ * hg.scalarLp b₀ 2 W F) ∧
    (⨆ x ∈ U, ‖Z x‖ₑ) ≤ ENNReal.ofReal S *
      (ENNReal.ofReal (r ^ (-(1/2:ℝ))) * hg.scalarLp b₀ 6 W F +
       ENNReal.ofReal (r ^ (1/2:ℝ)) * hg.scalarLp b₀ 6 W dF)

/-- A family can be empty, and its centres need not be distinct.
The multiplicity is counted with the given indices. -/
structure ControlledCover [T2Space M] (hg : IsRiemannian I g) (r S N : ℝ)
    {ι : Type k} (p : ι → M) : Prop where
  complete : hg.LengthComplete
  scale : r ∈ Ioc (0:ℝ) 1
  sobolev : 1 ≤ S
  multiplicity : 1 ≤ N
  countable : Countable ι
  cover : ∀ x : M, ∃ i, x ∈ hg.spatialBall (p i) r
  overlap : ∀ x : M, {i | x ∈ hg.spatialBall (p i) (4*r)}.Finite ∧
    ({i | x ∈ hg.spatialBall (p i) (4*r)}.ncard : ℝ) ≤ N
  volume : ∀ i, hg.spatialVolume b₀ (hg.spatialBall (p i) (4*r)) ≤ ENNReal.ofReal (N*r^3)
  bounds : ∀ i, LocalBounds.{u,v,w} hg r S (p i)

variable [T2Space M] {hg : IsRiemannian I g} {r S N : ℝ} {ι : Type k} {p : ι → M}

namespace ControlledCover

variable (h : ControlledCover.{u,v,w,k} hg r S N p)
include h

theorem cover_eq : (⋃ i, hg.spatialBall (p i) r) = univ :=
  eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (h.cover x)

theorem overlap_finset (x : M) (J : Finset ι)
    (hj : ∀ i ∈ J, x ∈ hg.spatialBall (p i) (4*r)) : (J.card : ℝ) ≤ N := by
  refine le_trans ?_ (h.overlap x).2
  have hc := ncard_le_ncard (show (J : Set ι) ⊆ {i | x ∈ hg.spatialBall (p i) (4*r)}
    from fun _ hi => hj _ hi) (h.overlap x).1
  rw [ncard_coe_finset] at hc
  exact_mod_cast hc

theorem volume_lt_top (i : ι) : hg.spatialVolume b₀ (hg.spatialBall (p i) (4*r)) < ⊤ :=
  (h.volume i).trans_lt ENNReal.ofReal_lt_top

variable {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {V : M → Type w} [TopologicalSpace (TotalSpace B V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle B V] [VectorBundle ℝ B V]
    [ContMDiffVectorBundle ∞ B V I] [IsContMDiffRiemannianBundle I ∞ B V]
    {D : CovariantDerivative I B V} {Z : ∀ x, V x}

theorem c3 (i : ι) (hd : Current.SmoothConnection D) (hm : D.IsMetricCompatible)
    (hZ : ContMDiff I ((I).prod 𝓘(ℝ,B)) 1 (T% Z)) :
    let F := fun x => ‖Z x‖
    let W := hg.spatialBall (p i) (4*r)
    hg.scalarLp b₀ 6 (hg.spatialBall (p i) r) F ≤ ENNReal.ofReal S *
      (hg.scalarLp b₀ 2 W (Green.derivativeLength hg D Z) +
       ENNReal.ofReal r⁻¹ * hg.scalarLp b₀ 2 W F) :=
  (h.bounds i D hd hm Z hZ).1

theorem c4 (i : ι) (hd : Current.SmoothConnection D) (hm : D.IsMetricCompatible)
    (hZ : ContMDiff I ((I).prod 𝓘(ℝ,B)) 1 (T% Z))
    {x : M} (hx : x ∈ hg.spatialBall (p i) r) :
    let W := hg.spatialBall (p i) (4*r)
    ‖Z x‖ₑ ≤ ENNReal.ofReal S *
      (ENNReal.ofReal (r ^ (-(1/2:ℝ))) * hg.scalarLp b₀ 6 W (fun y => ‖Z y‖) +
       ENNReal.ofReal (r ^ (1/2:ℝ)) * hg.scalarLp b₀ 6 W (Green.derivativeLength hg D Z)) :=
  (le_iSup₂ x hx).trans (h.bounds i D hd hm Z hZ).2

end ControlledCover
end Curvature.Sequence
