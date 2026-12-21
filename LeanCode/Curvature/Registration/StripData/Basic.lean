import Curvature.Registration.StripData.Physical
import Curvature.Registration.StripData.Speed
import Curvature.Registration.BoostDerivatives.Manifold

/-!
# Geometry of a registered strip

Definition 125.10 (`st:fd188-1:strip-data`). The graph and the
strip take values in the actual shifted physical cut. Its inverse
is an oriented isometry in the other direction, supplying the
normal comparison also at the two included graph faces. The patches
and normal transport use the full original fibres.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace FamilyParameters
variable (p : FamilyParameters)

def strip (h : X → ℝ) : Set Model :=
  {z | ‖z.2‖ < p.R₂ ∧ z.1 ∈ Icc (h z.2) 0}
def radius (d τ : ℝ) := p.R₁ - p.cb * (τ + C*d)
def region (d : ℝ) (h : X → ℝ) : Set Model :=
  {z | -(C*d) ≤ z.1 ∧ z.1 ∈ Icc (h z.2) 0 ∧ ‖z.2‖ ≤ p.radius d z.1}

end FamilyParameters

variable {K v₀ η : ℝ} (W : StripWindow K v₀) (p : FamilyParameters)

abbrev StripCap (R : UnitSlab true) :=
  OpenPartialHomeomorph (W.Original W.b) (R.Slice (UnitTime.zero true))

/-- The matching diffeomorphism is on the physical terminal leaf.
In particular its pullback equalities use the registration scale. -/
structure StripPatch (R : UnitSlab true) (q : W.Original W.b) (ψ : StripCap W R) : Prop where
  center : q ∈ ψ.source
  origin : ψ q = R.ι 0
  smooth : ContMDiffOn S S ∞ ψ ψ.source
  inverse : ContMDiffOn S S ∞ ψ.symm ψ.target
  first : ∀ x ∈ ψ.source, inducedField S S ψ (R.γ (UnitTime.zero true)) x =
    ((W.r^2)⁻¹ • W.g₀ W.b) x
  second : ∀ x ∈ ψ.source, inducedField S S ψ (R.k (UnitTime.zero true)) x =
    (W.r⁻¹ • W.k₀ W.b) x
  covers : ∀ x ∈ closedBall (0:X) p.R₂, R.ι x ∈ ψ.target

/-- An isometric embedding of the closed-in-time strip. The inverse
on its image has an open domain in the cut and local chart extensions
through both physical faces. -/
structure StripEmbedding (R : UnitSlab true) (h : X → ℝ) where
  Φ : Model → W.Cut
  Ψ : W.Cut → R.M
  O : Set W.Cut
  maps : MapsTo Φ (p.strip h) O
  smooth : ContMDiffOn D₄ A ∞ Φ (p.strip h)
  germs : ∀ z ∈ p.strip h, ∀ a : W.Cut, Φ z ∈ (extChartAt A a).source →
    Coarea.ExtendsAt ∞ (p.strip h) z (extChartAt A a ∘ Φ)
  isometry : IsometryOn A A W.metric R.g O Ψ
  future : ∀ x ∈ O, ∀ v, W.slab.slab.orientation.future x v →
    R.C.orientation.future (Ψ x) (mfderiv A A Ψ x v)
  inverse : ∀ z ∈ p.strip h, Ψ (Φ z) = R.Y z
  past : ∀ z ∈ p.strip h, W.clock (Φ z) = -W.d ↔ z.1 = h z.2
  normal : ∀ x : X, ‖x‖ < p.R₂ →
    mfderiv A A Ψ (Φ (0,x)) (normal A W.metric W.clock (Φ (0,x))) = R.T (Ψ (Φ (0,x)))

namespace StripEmbedding

variable {p W} {R : UnitSlab true} {h : X → ℝ} (e : StripEmbedding W p R h)

def graphMap (x : X) := e.Φ (h x,x)
def graph (_e : StripEmbedding W p R h) (r : ℝ) : Set Model := (fun x => (h x,x)) '' ball 0 r
def graphMetric := inducedField S A e.graphMap W.metric
def T₀ (x : X) := mfderiv A A e.Ψ (e.graphMap x) (Curvature.normal A W.metric W.clock (e.graphMap x))

end StripEmbedding

variable {c : Choices} {s : Setup c} (D : ReferenceData s)
    (B : SignedWitness true p.M η) (q : W.Original W.b) (ψ : StripCap W B.R)

structure StripData where
  size : η ∈ Ioc (0:ℝ) p.ηg
  short : W.d ≤ p.c
  witness : B.For D
  patch : StripPatch W p B.R q ψ
  h : X → ℝ
  regular : ∃ U : Set X, IsOpen U ∧ closedBall 0 p.R₂ ⊆ U ∧
    ContDiffOn ℝ ∞ h U ∧ ∀ x ∈ U, h x ∈ Ioo (-(FamilyParameters.C * W.d)) 0
  embedding : StripEmbedding W p B.R h
  pa : X → W.Original W.a
  past : ∀ x : X, ‖x‖ < p.R₂ → (pa x).val = (embedding.graphMap x).val
  terminal : ∀ x : X, ‖x‖ < p.R₂ → (ψ.symm (B.R.ι x)).val = (embedding.Φ (0,x)).val
  metric : ∀ x : X, ‖x‖ < p.R₂ → ∀ v : X,
    (9*p.A)⁻¹ * ‖v‖^2 ≤ embedding.graphMetric x v v ∧
    embedding.graphMetric x v v ≤ 9*p.A * ‖v‖^2
  tilt : ∀ x : X, ‖x‖ < p.R₂ →
    -B.R.g (embedding.Ψ (embedding.graphMap x)) (embedding.T₀ x)
      (B.R.T (embedding.Ψ (embedding.graphMap x))) ≤ 5/4
  slope : ∀ x : X, ‖x‖ < p.R₂ → ‖fderiv ℝ h x‖ ≤ p.C₀
  pullback : W.transport W.a W.b ⁻¹' ((ψ.symm ∘ B.R.ι) '' ball 0 p.Rin) ⊆
    pa '' ball 0 p.R₁
  displacement : ∀ x : X, ‖x‖ < p.RV → ∃ y : X, ‖y‖ < p.R₂ ∧
    W.transport W.a W.b (pa x) = ψ.symm (B.R.ι y) ∧ ‖y-x‖ ≤ p.C₀ * W.d

end Curvature.Registration
