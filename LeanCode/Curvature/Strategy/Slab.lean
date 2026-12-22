import Curvature.Connection.Entries
import Curvature.Connection.Setting.Slab
import Curvature.Geometry.MaximalSlab.Restriction
import Curvature.Geometry.OpenVolume

/-!
# Framed maximal slabs

Items (S1) and (S3) of `st:strategyoftheproof:setting`. A framed slab is a maximal slab
over `[0,τ]` with a smooth adapted orthonormal frame, whose first vector is the future
unit normal. All smoothness is up to the two time faces. The product flows from the
initial leaf along the normal velocity, preserves the leaf volumes and is a normal
product with zero shift.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion)
open Connection (lower sign)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

/-- A maximal slab over `[0,τ]` with a smooth orthonormal frame adapted to the clock. -/
structure Slab where
  M : Type u
  [topology : TopologicalSpace M]
  [charts : ChartedSpace (EuclideanHalfSpace 4) M]
  [manifold : IsManifold (𝓡∂ 4) ∞ M]
  [hausdorff : T2Space M]
  [countable : SecondCountableTopology M]
  g : BilinearField (𝓡∂ 4) M
  t : M → ℝ
  o : DivCurl.TimeOrientation (𝓡∂ 4) g
  τ : ℝ
  positive : 0 < τ
  [leafCharts : ∀ s : Time.Domain.closedInterval positive,
    ChartedSpace X (Leaf (Time.Domain.closedInterval positive) t s)]
  [leafManifold : ∀ s : Time.Domain.closedInterval positive,
    IsManifold 𝓘(ℝ,X) ∞ (Leaf (Time.Domain.closedInterval positive) t s)]
  maximal : MaximalSlab g (Time.Domain.closedInterval positive) t 0 τ o
  frame : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) p)
  orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (frame p) 0
  first : ∀ p, frame p 0 = normal (𝓡∂ 4) g t p
  smooth : ∀ i, SmoothField (𝓡∂ 4) (fun p => frame p i)

namespace Slab

attribute [instance] topology charts manifold hausdorff countable leafCharts leafManifold

variable (S : Slab.{u})

instance : MeasurableSpace S.M := borel S.M
instance : BorelSpace S.M := ⟨rfl⟩

/-- The time interval. -/
abbrev J : Time.Domain := Time.Domain.closedInterval S.positive

theorem mem_J {s : ℝ} : s ∈ S.J.carrier ↔ 0 ≤ s ∧ s ≤ S.τ := Iff.rfl

/-- The first and the last time. -/
def zero : S.J := ⟨0,le_rfl,S.positive.le⟩
def last : S.J := ⟨S.τ,S.positive.le,le_rfl⟩

/-- The full leaves. -/
abbrev Leaf (s : S.J) := Temporal.Leaf S.J S.t s

/-- The leaf inclusions. -/
abbrev j (s : S.J) : S.Leaf s → S.M := inclusion S.J S.t s

instance (s : S.J) : SecondCountableTopology (S.Leaf s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The frame as four vector fields. -/
def e (μ : Fin 4) (p : S.M) : TangentSpace A₄ p := S.frame p μ

/-- The lapse. -/
def n (p : S.M) : ℝ := lapse A₄ S.g S.t p

theorem metric : IsLorentzian A₄ S.g := S.maximal.metric

/-- The associated connection setting. -/
def setting : Connection.Setting A₄ S.g S.t :=
  S.maximal.toSetting S.frame S.orthonormal S.first S.smooth

theorem setting_e : S.setting.e = S.e := rfl

theorem setting_metric : S.setting.metric = S.metric := rfl

theorem e_zero : S.e 0 = normal A₄ S.g S.t := funext S.first

theorem gram (p : S.M) (α β : Fin 4) :
    S.g p (S.e α p) (S.e β p) = if α = β then sign α else 0 := S.orthonormal p α β

theorem n_pos (p : S.M) : 0 < S.n p := lapse_pos (S.maximal.timelike p)

theorem n_smooth : SmoothScalar A₄ S.n := S.setting.lapse_smooth

/-- The induced metric of a leaf. -/
abbrev h (s : S.J) : BilinearField S₃ (S.Leaf s) := inducedField S₃ A₄ (S.j s) S.g

theorem riemannian (s : S.J) : IsRiemannian S₃ (S.h s) := (S.maximal.level s).spatial

/-- The second fundamental form of a leaf, with the sign of (S1). -/
abbrev k (s : S.J) : BilinearField S₃ (S.Leaf s) := (S.maximal.spacelike s).k

/-- The Riemannian measure of a leaf. -/
def μ (s : S.J) : Measure (S.Leaf s) := volumeMeasure (S.riemannian s)

theorem μ_eq (s : S.J) : S.μ s = S.maximal.volume s := rfl

instance (s : S.J) : SigmaFinite (S.μ s) := ((S.riemannian s).open_volume _).1

instance (s : S.J) : (S.μ s).IsOpenPosMeasure := ((S.riemannian s).open_volume _).2

instance (s : S.J) : IsLocallyFiniteMeasure (S.μ s) :=
  ((S.riemannian s).toSmoothMetric.volumeMeasure_properties _).1

/-- The positive spacetime volume. -/
def dM : Measure S.M := S.maximal.spaceVolume

/-- The part of the slab at times at most `s`. -/
def cut (s : ℝ) : Set S.M := S.t ⁻¹' Icc 0 s

theorem cut_last : S.cut S.τ = univ :=
  eq_univ_of_forall fun p => S.maximal.values p

/-- The flow of the normal velocity from the initial leaf. -/
def flow (s : S.J) : S.Leaf S.zero ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf s := S.maximal.flow S.zero s

/-- The normal product with labels in the initial leaf. -/
def X (z : ℝ × S.Leaf S.zero) : S.M := S.maximal.product S.zero z

theorem X_flow (s : S.J) (z : S.Leaf S.zero) : S.X (s,z) = S.j s (S.flow s z) := rfl

theorem t_X (s : S.J) (z : S.Leaf S.zero) : S.t (S.X (s,z)) = s := (S.flow s z).property

theorem flow_zero (z : S.Leaf S.zero) : S.flow S.zero z = z := S.maximal.flow_self S.zero z

/-- The product is a normal product: its velocity is `nT` and its shift is zero. -/
theorem product : NormalLapse.Product (V := Harmonic.X) A₄ S.g S.J S.t S.X :=
  S.maximal.normal_record S.zero

/-- The flow preserves the leaf measures. -/
theorem flow_volume (s : S.J) : MeasurePreserving (S.flow s) (S.μ S.zero) (S.μ s) :=
  S.maximal.flow_volume S.zero s

theorem flow_comap (s : S.J) : (S.μ s).comap (S.flow s) = S.μ S.zero :=
  S.maximal.flow_comap S.zero s

/-- Both time faces are null sets. -/
theorem caps_null : S.dM (S.t ⁻¹' {0,S.τ}) = 0 := S.maximal.caps_null

/-- `dM = n ds dμ_s`, along the leaves and in the product. -/
theorem density : S.dM = (S.maximal.slab.joint (EuclideanSpace.basisFun (Fin 3) ℝ)).withDensity
      (fun p => ENNReal.ofReal (S.n p)) ∧
    S.dM = ((((MeasureTheory.volume : Measure ℝ).restrict S.J.carrier).prod
      (S.μ S.zero)).map S.X).withDensity (fun p => ENNReal.ofReal (S.n p)) :=
  S.maximal.volume_product S.zero

/-- The lowered connection coefficients `g(D_{e_μ} e_β, e_α)`. -/
def conn (μ α β : Fin 4) (p : S.M) : ℝ := lower (S.setting.A μ p) α β

theorem conn_eq (μ α β : Fin 4) (p : S.M) :
    S.conn μ α β p = S.g p (S.metric.vectorDerivative (S.e β) p (S.e μ p)) (S.e α p) :=
  S.setting.lower_Aform p _ α β

end Slab
end Curvature.Strategy
