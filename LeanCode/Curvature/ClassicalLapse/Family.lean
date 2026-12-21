import Curvature.ClassicalLapse.Family.Norms
import Curvature.Introduction.Size
import Curvature.Hilbert.ManifoldEnergy

/-!
# Normal-flow families of finite spatial orders

Definition 136.1 (`st:classical-lapse:family`). The time interval is
closed and nondegenerate. A real time argument outside it carries no
conditions. The evolution equations are evaluated on fixed tangent
vectors in label space and every time derivative is relative to the
interval. All Hilbert space sizes are allowed to be infinite until
the corresponding finiteness hypothesis is imposed.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

/-- Continuity of all spatial partials including at both time faces. -/
def SpatialRegular (J : Set ℝ) (U : Set X) (f : ℝ → X → ℝ) : Prop :=
  ∀ β : Index, ContinuousOn (fun z : ℝ × X => classicalPartial β (f z.1) z.2) (J ×ˢ U)

/-- A time derivative for each of the spatial partials, continuous
jointly in time and space. -/
def TimeRegular (J : Set ℝ) (U : Set X) (f : ℝ → X → ℝ) : Prop :=
  SpatialRegular J U f ∧ ∀ β : Index,
    (∀ y ∈ U, DifferentiableOn ℝ (fun t => classicalPartial β (f t) y) J) ∧
    ContinuousOn (fun z : ℝ × X => derivWithin (fun t => classicalPartial β (f t) z.2) J z.1)
      (J ×ˢ U)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M}

def square (g k : BilinearField I M) (p : M) (v w : TangentSpace I p) :=
  k p v ((g p).inverse (k p w))

def hessian (hg : IsRiemannian I g) (f : M → ℝ) (p : M) (v w : TangentSpace I p) :=
  Tensor.evaluate Fin.elim0 ![v,w] (Tensor.hessian Initial.basis hg.toSmoothMetric f p)

variable [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] {N : ℕ}

def packetAt (hg : IsRiemannian I g) {k : BilinearField I M}
    (hk : Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField k) univ) (j : ℕ) : ℝ≥0∞ :=
  hg.tensorL2 (Tensor.ofFormField k) + hg.intrinsicSize hk.coarea j

structure Family (A : Atlas M N) (a b base : ℝ) where
  lt : a < b
  base_mem : base ∈ Icc a b
  g : ℝ → BilinearField I M
  k : ℝ → BilinearField I M
  n : ℝ → M → ℝ
  metric : ∀ t ∈ Icc a b, IsRiemannian I (g t)
  k_regular : ∀ t ∈ Icc a b, Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField (k t)) univ
  symmetric : ∀ t ∈ Icc a b, ∀ p : M, ∀ v w, k t p v w = k t p w v
  n_smooth : ∀ t ∈ Icc a b, ContMDiff I ℝ₀ ∞ (n t)
  /- (F1) -/
  g_reg : ∀ i j l, TimeRegular (Icc a b) (A.chart i).target
    (fun t y => metricMatrix (A.chart i) (g t) y j l)
  k_reg : ∀ i j l, TimeRegular (Icc a b) (A.chart i).target
    (fun t y => metricMatrix (A.chart i) (k t) y j l)
  n_reg : ∀ i, SpatialRegular (Icc a b) (A.chart i).target (fun t => A.scalar (n t) i)
  /- (F2) -/
  evolution : ∀ t ∈ Icc a b, ∀ p : M, ∀ v w,
    HasDerivWithinAt (fun s => g s p v w) (-2 * n t p * k t p v w) (Icc a b) t
  second : ∀ t, ∀ ht : t ∈ Icc a b, ∀ p : M, ∀ v w,
    HasDerivWithinAt (fun s => k s p v w)
      (-hessian (metric t ht) (n t) p v w + n t p *
        ((metric t ht).ricciValue p v w - 2 * square (g t) (k t) p v w)) (Icc a b) t
  trace : ∀ t, ∀ ht : t ∈ Icc a b, ∀ p, Initial.trace (metric t ht) (k t) p = 0
  lapse : ∀ t, ∀ ht : t ∈ Icc a b, ∀ p, Harmonic.laplacian (metric t ht) (n t) p =
    n t p * Initial.normSq (metric t ht) (k t) p
  /- (F3) -/
  n_range : ∀ t ∈ Icc a b, ∀ p, n t p ∈ Ioc 0 1
  /- (F4) -/
  c : ℝ
  one : 1 ≤ c
  comparison : ∀ i, Comparison (g base) (A.chart i) (A.chart i).source c
  initial_g : ∀ q, InH q (A.first (g base))
  initial_k : ∀ q, InH q (A.form (k base))
  /- (F5) -/
  k_finite : (⨆ t : Icc a b, ⨆ p, ENNReal.ofReal
    ((metric t.val t.property).tensorNorm (Tensor.ofFormField (k t.val) p))) < ⊤
  packet_finite : ∀ j, (⨆ t : Icc a b, packetAt (metric t.val t.property)
    (k_regular t.val t.property) j) < ⊤
  /- (F6) -/
  S₀ : ℝ
  sobolev : Hilbert.ManifoldEnergy.SobolevBound (metric base base_mem) S₀
  normalized : ∀ t ∈ Icc a b, ∀ ε : ℝ, 0 < ε →
    ∃ K : Set M, IsCompact K ∧ ∀ p ∉ K, |1-n t p| < ε

end Curvature.ClassicalLapse
