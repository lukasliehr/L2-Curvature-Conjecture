import Curvature.Final.Continuation.Assembly
import Curvature.Final.Continuation.SmoothDevelopment
import Curvature.Introduction.Assembly.FullLeaves

/-!
# The geometry of a smooth development over a closed interval

Item (1) of Theorem `thm:main`. The record `SmoothDevelopment.Geometry` has one field for each
sentence of the item. Every smooth admissible normalized maximal development over `[0,T]` has these
properties (`SmoothDevelopment.geometry`), so they do not depend on its construction.
-/

open Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature
open Harmonic (X)
open Temporal (inclusion)

local notation "S" => 𝓘(ℝ,X)

universe u v w z

namespace SmoothDevelopment

variable {D : MaximalData.{u}} (𝒟 : SmoothDevelopment.{u,v,w,z} D)

/-- The gradient of the clock. -/
abbrev grad (p : 𝒟.M) : TangentSpace 𝒟.I p := gradient 𝒟.I 𝒟.g 𝒟.t p

/-- The lapse `n = (-g(grad t,grad t))^(-1/2)`. -/
abbrev n (p : 𝒟.M) : ℝ := lapse 𝒟.I 𝒟.g 𝒟.t p

/-- The unit normal `𝒯 = -n grad t`. -/
abbrev 𝒯 (p : 𝒟.M) : TangentSpace 𝒟.I p := normal 𝒟.I 𝒟.g 𝒟.t p

/-- The full leaf `Σ_s = {p | t p = s}` with its fibre charts. -/
abbrev Leaf (s : 𝒟.J) := Temporal.Leaf 𝒟.J.toDomain 𝒟.t s

/-- The inclusion `j_s` of the full leaf. -/
abbrev incl (s : 𝒟.J) : 𝒟.Leaf s → 𝒟.M := inclusion 𝒟.J.toDomain 𝒟.t s

/-- The induced metric `g(s) = j_s^* g`. -/
abbrev leafMetric (s : 𝒟.J) : BilinearField S (𝒟.Leaf s) := inducedField S 𝒟.I (𝒟.incl s) 𝒟.g

/-- The second form `k(s)` of the full leaf. -/
abbrev second (s : 𝒟.J) : BilinearField S (𝒟.Leaf s) := (𝒟.dev.space.spacelike s).k

/-- The time zero. -/
abbrev zero : 𝒟.J := ⟨0,𝒟.J.zero⟩

/-- Item (1) of `thm:main`. Each field is one sentence of the item. -/
structure Geometry (T : ℝ) : Prop where
  /-- The interval is `[0,T]` with `T > 0`. -/
  positive : 0 < T
  interval : 𝒟.J.carrier = Icc 0 T
  /-- The clock is smooth, with local smooth extensions at the caps, and has range `[0,T]`. -/
  clock : SmoothScalar 𝒟.I 𝒟.t ∧ range 𝒟.t = Icc 0 T
  /-- The gradient of the clock is timelike and lies in the past cone. -/
  gradient : ∀ p, Timelike 𝒟.g (𝒟.grad p) ∧ Causal.Future 𝒟.I 𝒟.g 𝒟.𝒯 p (-𝒟.grad p)
  /-- The future causal vectors of the orientation by the clock. -/
  future : ∀ p (V : TangentSpace 𝒟.I p), Causal.Future 𝒟.I 𝒟.g 𝒟.𝒯 p V ↔
    V ≠ 0 ∧ 𝒟.g p V V ≤ 0 ∧ 𝒟.g p (-𝒟.grad p) V < 0
  /-- The metric is a smooth Lorentzian metric on a four-manifold with `Ric = 0` everywhere. -/
  dimension : finrank ℝ 𝒟.E = 4
  metric : IsLorentzian 𝒟.I 𝒟.g
  vacuum : metric.toSmoothMetric.Vacuum
  /-- The full leaves are smooth embedded spacelike submanifolds. -/
  leaf : ∀ s, ContMDiff S 𝒟.I ∞ (𝒟.incl s) ∧ Topology.IsEmbedding (𝒟.incl s) ∧
    (∀ p, Function.Injective (mfderiv S 𝒟.I (𝒟.incl s) p)) ∧ IsRiemannian S (𝒟.leafMetric s)
  /-- `k(s)(Y,Z) = -g(𝐃_Y 𝒯,Z)` with the ambient connection. -/
  second_form : ∀ s (p : 𝒟.Leaf s) (Y Z : TangentSpace S p), 𝒟.second s p Y Z =
    -𝒟.g p.val (metric.vectorDerivative 𝒟.𝒯 p.val (mfderiv S 𝒟.I (𝒟.incl s) p Y))
      (mfderiv S 𝒟.I (𝒟.incl s) p Z)
  /-- The manifold boundary consists of the two caps. -/
  boundary : 𝒟.I.boundary 𝒟.M = 𝒟.t ⁻¹' {0} ∪ 𝒟.t ⁻¹' {T}
  /-- The product is a smooth diffeomorphism `X : [0,T] × Σ → 𝓜` with `X(0,x) = ι(x)`,
  `t(X(s,x)) = s` and `dX(∂_s,0) = n 𝒯`. Here `∂_s` has the value one under the differential of
  the inclusion into `ℝ`, also at both ends. The time differential is the derivative within
  `[0,T]` in the real time variable. -/
  product : haveI : Fact (0 < T) := ⟨positive⟩
    ∃ Φ : (Icc (0:ℝ) T × D.M) ≃ₘ^∞⟮(𝓡∂ 1).prod S,𝒟.I⟯ 𝒟.M,
      (∀ s x, Φ (s,x) = 𝒟.F (s.val,x)) ∧
      (∀ x, 𝒟.F (0,x) = 𝒟.ι x) ∧ (∀ s x, 𝒟.t (Φ (s,x)) = s.val) ∧
      ∀ s x (τ : TangentSpace (𝓡∂ 1) s),
        mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (Subtype.val : Icc (0:ℝ) T → ℝ) s τ = (1:ℝ) →
        mfderiv ((𝓡∂ 1).prod S) 𝒟.I Φ (s,x) (τ,(0 : TangentSpace S x)) =
            𝒟.n (Φ (s,x)) • 𝒟.𝒯 (Φ (s,x)) ∧
          HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝒟.I (fun r => 𝒟.F (r,x)) (Icc 0 T) s.val
            (ContinuousLinearMap.toSpanSingleton ℝ
              (mfderiv ((𝓡∂ 1).prod S) 𝒟.I Φ (s,x) (τ,(0 : TangentSpace S x))))
  /-- The leaves are complete for `g(s)` and Cauchy. -/
  complete : ∀ s, (𝒟.dev.space.slab.slice_metric s).LengthComplete
  cauchy : ∀ s ∈ 𝒟.J.carrier, Causal.Cauchy 𝒟.I 𝒟.g 𝒟.𝒯 (𝒟.I.boundary 𝒟.M) 𝒟.t s
  /-- For `ι₀ = X_0 : Σ → Σ_0` one has `j_0 ∘ ι₀ = ι`, `ι₀^* g(0) = g₀` and `ι₀^* k(0) = k₀`. -/
  initial : 𝒟.incl 𝒟.zero ∘ 𝒟.dev.product.map 𝒟.zero = 𝒟.ι ∧
    inducedField S S (𝒟.dev.product.map 𝒟.zero) (𝒟.leafMetric 𝒟.zero) = D.g ∧
    inducedField S S (𝒟.dev.product.map 𝒟.zero) (𝒟.second 𝒟.zero) = D.k
  /-- `tr k(s) = 0` on every leaf. -/
  maximal : ∀ s (p : 𝒟.Leaf s),
    Initial.trace (𝒟.dev.space.slab.slice_metric s) (𝒟.second s) p = 0
  /-- `n → 1` at infinity on every leaf. -/
  asymptotic : ∀ s, ∀ ε : ℝ, 0 < ε → ∃ K : Set (𝒟.Leaf s), IsCompact K ∧
    ∀ p, p ∉ K → |𝒟.n (𝒟.incl s p) - 1| < ε
  /-- The lapse, `X` and `X⁻¹` are smooth at both caps in the local extension sense. -/
  lapse : SmoothScalar 𝒟.I 𝒟.n
  caps : Temporal.ProductConclusion 𝒟.I 𝒟.g 𝒟.J.toDomain 𝒟.t 𝒟.zero 𝒟.ι 𝒟.F

/-- Every smooth admissible normalized maximal development over `[0,T]` has all the properties of
item (1). -/
theorem geometry {T : ℝ} (hT : 0 < T) (hJ : 𝒟.J.carrier = Icc 0 T) : 𝒟.Geometry T := by
  haveI : Fact (0 < T) := ⟨hT⟩
  have h := 𝒟.dev.space
  have hg (p : 𝒟.M) : Timelike 𝒟.g (𝒟.grad p) := h.slab.timelike p
  exact {
    positive := hT
    interval := hJ
    clock := ⟨𝒟.clock,h.onto.trans hJ⟩
    gradient := fun p => ⟨hg p,(h.future_causal p _).mpr (by
      have hn : 𝒟.g p (-𝒟.grad p) (-𝒟.grad p) < 0 := by simpa [Timelike] using hg p
      exact ⟨fun h₀ => by rw [h₀,map_zero] at hn; exact lt_irrefl _ hn,hn.le,hn⟩)⟩
    future := h.future_causal
    dimension := h.slab.dimension
    metric := h.slab.metric
    vacuum := 𝒟.dev.vacuum
    leaf := fun s => ⟨h.slab.smooth s,h.slab.embedding s,h.slab.immersion s,h.slab.slice_metric s⟩
    second_form := fun s p Y Z => (h.ambient_second 𝒟.clock s p Y Z).2
    boundary := h.boundary_caps hT hJ
    product := ⟨𝒟.dev.closedDiffeomorph 𝒟.clock hJ,fun _ _ => rfl,𝒟.dev.initial,
      fun s x => 𝒟.dev.product.level _ (hJ.ge s.property) x,
      (𝒟.dev.product.real_time h hJ (𝒟.dev.smooth_closedProduct 𝒟.clock hJ)).2⟩
    complete := 𝒟.dev.complete
    cauchy := 𝒟.dev.cauchy
    initial := 𝒟.dev.full_leaves.2.2
    maximal := 𝒟.dev.maximal
    asymptotic := 𝒟.dev.asymptotic
    lapse := (h.clock_normal 𝒟.clock).2.1
    caps := 𝒟.dev.smooth_product 𝒟.clock }

end SmoothDevelopment
end Curvature
