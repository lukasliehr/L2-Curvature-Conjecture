import Curvature.Coulomb.Data.Leaves
import Curvature.Coulomb.Window.Paths
import Curvature.Geometry.ComparableCoordinates

/-!
# Classical buffer data

Definition `st:fm042-1:classical-buffer-data`. A buffer on `[s,b]` with bounds `(c,λ,C_S,H)` is a
vacuum normal product with maximal leaves, uniform coordinate bounds, smooth coordinate paths
and a bound for the sum of the intrinsic norms on every leaf. For `s < b` the product lives on
`[s,b] × ℝ³`. A singleton is one leaf of a smooth normal product on a longer interval, so its
lapse, second form, acceleration and `D𝐑` are defined, and all conditions concern this leaf.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Optical
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open CoordinateDensity (matrix)
open Sobolev (classicalGradient)
open Window (BoundedPath SobolevPath)

local notation "I" => 𝓘(ℝ, X)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

namespace Leaf

variable {J : Time.Domain} (P : SlabMetric J)

/-- The coordinate array `(g_ij)` at time t. -/
def array (t : ℝ) (x : X) : Mat₃ := matrix (fun y : X => P.h (t,y) : BilinearField I X) x

open Classical in
/-- The coordinate array `(k_ij)` at time t. -/
def secondArray (t : ℝ) (x : X) : Mat₃ :=
  if ht : t ∈ J.carrier then components₂ (k P ⟨t,ht⟩) x else 0

theorem secondArray_eq (r : J) : secondArray P r.val = components₂ (k P r) :=
  funext fun _ => dif_pos r.property

private theorem le_sum (a b c d e f g h i j k : ℝ≥0∞) :
    let s := a + b + c + d + e + f + g + h + i + j + k
    (a ≤ s ∧ b ≤ s ∧ c ≤ s ∧ d ≤ s) ∧ (e ≤ s ∧ f ≤ s ∧ g ≤ s ∧ h ≤ s) ∧ i ≤ s ∧ j ≤ s ∧ k ≤ s := by
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    repeat first | exact le_rfl | exact le_add_self | refine le_add_right ?_

/-- Every term of the sum is at most the sum. -/
theorem le_bounds (r : J) :
    let hg := riemannian P r
    let μ := volumeMeasure hg
    (eLpNorm (curvatureLength P r 0) 2 μ ≤ bounds P r ∧
      eLpNorm (curvatureLength P r 0) 3 μ ≤ bounds P r ∧
      eLpNorm (curvatureLength P r 0) 6 μ ≤ bounds P r ∧
      eLpNorm (curvatureLength P r 1) 2 μ ≤ bounds P r) ∧
    (eLpNorm (length hg (k P r)) ⊤ μ ≤ bounds P r ∧
      eLpNorm (length hg (k P r)) 2 μ ≤ bounds P r ∧
      eLpNorm (length hg (k P r)) 6 μ ≤ bounds P r ∧
      eLpNorm (length hg (cov hg.toSmoothMetric (k P r))) 2 μ ≤ bounds P r) ∧
    eLpNorm (vectorLength (metric P r) (acceleration P r)) ⊤ μ ≤ bounds P r ∧
    eLpNorm (derivativeLength hg (acceleration P r)) 3 μ ≤ bounds P r ∧
    eLpNorm (length hg (cov hg.toSmoothMetric (nk P r))) 3 μ ≤ bounds P r :=
  le_sum _ _ _ _ _ _ _ _ _ _ _

end Leaf

open Leaf (riemannian array secondArray)

/-- Classical buffer data on `[s,b]` with bounds `(c,λ,C_S,H)`. The smooth normal product `space`
has time interval J, equal to `[s,b]` if `s < b`. For `s = b` it is an interval of positive
length containing s, and the vacuum equation and all other conditions concern the leaf at s. -/
structure BufferData (s b c l C_S H : ℝ) where
  J : Time.Domain
  space : SlabMetric J
  le : s ≤ b
  subset : Icc s b ⊆ J.carrier
  full : s < b → J.carrier = Icc s b
  vacuum : space.lorentzian.toSmoothMetric.VacuumOn {q : J × X | cutClock J q ∈ Icc s b}
  maximal : ∀ (t : ℝ) (ht : t ∈ Icc s b) (x : X),
    traceForm (riemannian space ⟨t,subset ht⟩) (Leaf.k space ⟨t,subset ht⟩) x = 0
  c_pos : 0 < c
  lapse : ∀ t ∈ Icc s b, ∀ x : X, c ≤ space.n (t,x) ∧ space.n (t,x) ≤ 1
  one_le : 1 ≤ l
  comparable : ∀ (t : ℝ) (ht : t ∈ Icc s b),
    MetricWeights.Comparable (Leaf.metric space ⟨t,subset ht⟩) l
  one_le_S : 1 ≤ C_S
  sobolev : ∀ (t : ℝ) (ht : t ∈ Icc s b), IsSobolev (riemannian space ⟨t,subset ht⟩) C_S
  bounded_metric : ∀ r, BoundedPath s b ⊤ r (array space)
  bounded_inverse : ∀ r, BoundedPath s b ⊤ r fun t x => (array space t x)⁻¹
  bounded_lapse : ∀ r, BoundedPath s b ⊤ r fun t x => space.n (t,x)
  bounded_reciprocal : ∀ r, BoundedPath s b ⊤ r fun t x => (space.n (t,x))⁻¹
  metric_path : ∀ r, SobolevPath s b ⊤ r fun t => classicalGradient (array space t)
  lapse_path : ∀ r, SobolevPath s b ⊤ r fun t => classicalGradient fun x : X => space.n (t,x)
  second_path : ∀ r, SobolevPath s b ⊤ r (secondArray space)
  H_nonneg : 0 ≤ H
  bound : ∀ (t : ℝ) (ht : t ∈ Icc s b), Leaf.bounds space ⟨t,subset ht⟩ ≤ ENNReal.ofReal H

namespace BufferData

variable {s b c l C_S H t : ℝ} (B : BufferData s b c l C_S H)

/-- The time t as a point of the interval of the product. -/
def time (ht : t ∈ Icc s b) : B.J := ⟨t,B.subset ht⟩

/-- For `s < b` the vacuum equation holds at every point of the product. -/
theorem vacuum_full (hs : s < b) : B.space.lorentzian.toSmoothMetric.Vacuum := fun q =>
  B.vacuum q (B.full hs ▸ q.1.property : q.1.val ∈ Icc s b)

/-- Each leaf is connected and complete. -/
theorem isSlice (ht : t ∈ Icc s b) : IsSlice (riemannian B.space (B.time ht)) :=
  ⟨inferInstanceAs (ConnectedSpace X),
    (ComparableCoordinates.complete _ B.one_le (B.comparable t ht)).2.2.2.2⟩

/-- The coefficients satisfy the endpoint convention of the buffer spaces. -/
theorem joint : Connection.Buffer.JointSmooth s b B.space.n ∧
    Connection.Buffer.JointSmooth s b B.space.h := by
  have h {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × X → F}
      (hf : Slab.Smooth B.J.carrier f) : FamilySmooth s b f := by
    rcases B.le.eq_or_lt with hs | hs
    · subst hs
      exact familySmooth_singleton.mpr (hf.spatial (B.subset (left_mem_Icc.mpr le_rfl)))
    · exact (familySmooth_iff hs).mpr (B.full hs ▸ hf)
  exact ⟨(jointSmooth_iff B.le).mpr (h B.space.smooth_n),
    (jointSmooth_iff B.le).mpr (h B.space.smooth_h)⟩

/-- The geometric part of the definition. The time function has gradient `-n⁻²∂_t` with ∂_t
future, unit normal `T = n⁻¹∂_t` and lapse n. The leaves are embedded, also at the time faces.
Their induced metric is `g(t)`, their second form is `-𝐠(D_X T,Y)`, and `D_T T` is tangent. -/
theorem geometry (ht : t ∈ Icc s b) (x : X) :
    let q := slice (B.time ht) x
    let D := B.space.lorentzian.toSmoothMetric.vectorDerivative (Leaf.T B.space) q
    let L := mfderiv I A (slice (B.time ht)) x
    (dι q (gradient A B.space.field (cutClock B.J) q) = (-((B.space.n (t,x))⁻¹)^2,0) ∧
      dι q (Leaf.T B.space q) = ((B.space.n (t,x))⁻¹,0) ∧
      B.space.temporal.orientation.future q (Leaf.T B.space q) ∧
      Curvature.lapse A B.space.field (cutClock B.J) q = B.space.n (t,x)) ∧
    (Topology.IsEmbedding (slice (B.time ht)) ∧
      range (slice (B.time ht)) = {q | cutClock B.J q = t} ∧
      range L = {v | mvfderiv A (cutClock B.J) q v = 0}) ∧
    (∀ u v, Leaf.metric B.space (B.time ht) x u v = B.space.field q (L u) (L v)) ∧
    (∀ u v, Leaf.second B.space (B.time ht) x u v = -B.space.field q (D (L u)) (L v)) ∧
    L (Leaf.acceleration B.space (B.time ht) x) = D (Leaf.T B.space q) := by
  obtain ⟨h₁,h₂⟩ := B.space.normal_product
  obtain ⟨he,-,hr,hk⟩ := h₂ (B.time ht)
  refine ⟨h₁ _,⟨he,hr,hk x⟩,fun u v => ?_,fun u v => rfl,Leaf.acceleration_tangent _ _ x⟩
  rw [← Leaf.induced]
  rfl

/-- The restriction to one leaf is a singleton buffer with the same bounds. -/
def restrict (ht : t ∈ Icc s b) : BufferData t t c l C_S H :=
  have hs {r : ℝ} (hr : r ∈ Icc t t) : r ∈ Icc s b := le_antisymm hr.2 hr.1 ▸ ht
  have hB {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ} {f : ℝ → X → Y}
      (h : BoundedPath s b ⊤ r f) : BoundedPath t t ⊤ r f := by
    obtain ⟨F,-,h⟩ := h
    exact ⟨F,Connection.Buffer.path_singleton _ _ _,fun _ hr => h _ (hs hr)⟩
  have hH {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
      {r : ℕ} {f : ℝ → X → Y} (h : SobolevPath s b ⊤ r f) : SobolevPath t t ⊤ r f := by
    obtain ⟨F,-,h⟩ := h
    exact ⟨F,Connection.Buffer.path_singleton _ _ _,fun _ hr => h _ (hs hr)⟩
  { J := B.J
    space := B.space
    le := le_rfl
    subset := fun _ hr => B.subset (hs hr)
    full := fun h => absurd h (lt_irrefl _)
    vacuum := B.vacuum.mono fun _ hq => hs hq
    maximal := fun r hr => B.maximal r (hs hr)
    c_pos := B.c_pos
    lapse := fun r hr => B.lapse r (hs hr)
    one_le := B.one_le
    comparable := fun r hr => B.comparable r (hs hr)
    one_le_S := B.one_le_S
    sobolev := fun r hr => B.sobolev r (hs hr)
    bounded_metric := fun r => hB (B.bounded_metric r)
    bounded_inverse := fun r => hB (B.bounded_inverse r)
    bounded_lapse := fun r => hB (B.bounded_lapse r)
    bounded_reciprocal := fun r => hB (B.bounded_reciprocal r)
    metric_path := fun r => hH (B.metric_path r)
    lapse_path := fun r => hH (B.lapse_path r)
    second_path := fun r => hH (B.second_path r)
    H_nonneg := B.H_nonneg
    bound := fun r hr => B.bound r (hs hr) }

end BufferData
end Curvature.Coulomb
