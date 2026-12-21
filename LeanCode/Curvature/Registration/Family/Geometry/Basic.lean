import Curvature.Registration.Family.Geometry.Constants
import Curvature.Registration.Family.Geometry.Coordinates

/-!
# Strip geometry with independent parameters

Definition 125.5(ii) (st:fm188-1:family). All patches are sets in
the original full leaves. The isometric embedding of the closed
strip takes values in the rescaled physical cut. Its differential
and the two normal vectors are compared at the included faces.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
open ScalarRegion (column)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace FamilyConstants
variable (F : FamilyConstants)

def strip (h : X → ℝ) : Set Model :=
  {z | ‖z.2‖ < F.R₂ ∧ z.1 ∈ Icc (h z.2) 0}

def region (d : ℝ) (h : X → ℝ) : Set Model :=
  {z | -(F.ℓ d) ≤ z.1 ∧ z.1 ∈ Icc (h z.2) 0 ∧ ‖z.2‖ ≤ F.radius d z.1}

end FamilyConstants

structure FamilyGeometry {K v₀ : ℝ} (W : StripWindow K v₀) (F : FamilyConstants)
    (R : UnitSlab true) (ψ : StripCap W R) where
  length : F.C * W.d ∈ Ioc 0 (1/4)
  terminal_radius : (F.R₁ + F.Rin)/2 ≤ F.radius W.d 0
  h : X → ℝ
  regular : ∃ U : Set X, IsOpen U ∧ closedBall 0 F.R₂ ⊆ U ∧
    ContDiffOn ℝ ∞ h U ∧ ∀ x ∈ U, h x ∈ Ico (-(F.C * W.d)) 0
  Φ : Model → W.Cut
  smooth : ContMDiffOn D₄ A ∞ Φ (F.strip h)
  germs : ∀ z ∈ F.strip h, ∀ a : W.Cut, Φ z ∈ (extChartAt A a).source →
    Coarea.ExtendsAt ∞ (F.strip h) z (extChartAt A a ∘ Φ)
  embedding : Topology.IsEmbedding ((F.strip h).restrict Φ)
  isometry : ∀ z ∈ F.strip h, ∀ u v : Model,
    W.metric (Φ z) (mfderivWithin D₄ A Φ (F.strip h) z u)
      (mfderivWithin D₄ A Φ (F.strip h) z v) = R.coordMetric z u v
  oriented : ∀ z ∈ F.strip h, ∀ u : Model,
    W.slab.slab.orientation.future (Φ z) (mfderivWithin D₄ A Φ (F.strip h) z u) ↔
      R.C.orientation.future (R.Y z) (R.frame z.1 z.2 u)
  lower : ∀ z ∈ F.strip h, W.clock (Φ z) = -W.d ↔ z.1 = h z.2
  pa : X → W.Original W.a
  past : ∀ x : X, ‖x‖ < F.R₂ → (pa x).val = (Φ (h x,x)).val
  terminal : ∀ x : X, ‖x‖ < F.R₂ → (ψ.symm (R.ι x)).val = (Φ (0,x)).val
  target : ∀ x : X, ‖x‖ < F.R₂ → R.ι x ∈ ψ.target
  cap_normal : ∀ x : X, ‖x‖ < F.R₂ →
    mfderivWithin D₄ A Φ (F.strip h) (0,x) (R.coordT (0,x)) =
      Curvature.normal A W.metric W.clock (Φ (0,x))
  speed : ∀ y : R.M, ∀ V : TangentSpace A y, V = 0 ∨ Causal.Future A R.g R.T y V →
    ‖mvfderiv A R.P y V‖ ≤ F.C₀ * mvfderiv A R.τ y V
  slice_comparison : ∀ z ∈ SpatialCap.slab,
    SpatialCap.Comparable F.Λ (pullForm (column 0) (R.coordMetric z))
  slope : ∀ x ∈ ball (0:X) F.R₂, ‖fderiv ℝ h x‖ ≤ F.Λ
  T₀ : X → Model
  unit : ∀ x ∈ ball (0:X) F.RV, R.coordMetric (h x,x) (T₀ x) (T₀ x) = -1
  normal : ∀ x ∈ ball (0:X) F.RV, ∀ v, R.coordMetric (h x,x) (T₀ x)
    (column (fderiv ℝ h x) v) = 0
  future : ∀ x ∈ ball (0:X) F.RV, R.coordMetric (h x,x) (R.coordT (h x,x)) (T₀ x) < 0
  tilt : ∀ x ∈ ball (0:X) F.RV, -R.coordMetric (h x,x) (R.coordT (h x,x)) (T₀ x) ≤ F.Λ
  comparison : ∀ x ∈ ball (0:X) F.RV,
    SpatialCap.Comparable F.Λ (pullForm (column (fderiv ℝ h x)) (R.coordMetric (h x,x)))
  pullback : W.transport W.a W.b ⁻¹' ((ψ.symm ∘ R.ι) '' ball (0:X) F.Rin) ⊆
    pa '' ball 0 F.R₁
  displacement : ∀ x : X, ‖x‖ < F.RV → ∃ y : X, ‖y‖ < F.R₂ ∧
    W.transport W.a W.b (pa x) = ψ.symm (R.ι y) ∧ ‖y-x‖ ≤ F.C₀ * W.d

namespace FamilyGeometry
variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)

abbrev domain := F.strip G.h
def Ω := F.region W.d G.h
def graph (x : X) := (G.h x,x)
def ΓU := G.graph '' ball (0:X) F.RU
def ΓV := G.graph '' ball (0:X) F.RV
def pb (_G : FamilyGeometry W F R ψ) := ψ.symm ∘ R.ι
def inner := G.pb '' ball (0:X) F.Rin
def outer := G.pb '' ball (0:X) F.R₂
def U := W.transport W.a W.b ⁻¹' G.outer

include G in
theorem remains : 0 < F.R₁ - F.cb * (0 + F.C * W.d) :=
  (half_pos (add_pos F.R₁_pos F.pos)).trans_le G.terminal_radius

theorem height_smooth : ContDiffOn ℝ ∞ G.h (ball 0 F.R₂) := by
  obtain ⟨_,_,hs,hc,_⟩ := G.regular
  exact hc.mono (ball_subset_closedBall.trans hs)

theorem height {x : X} (hx : ‖x‖ ≤ F.R₂) : G.h x ∈ Ico (-(F.C * W.d)) 0 := by
  obtain ⟨_,_,hs,_,hh⟩ := G.regular
  exact hh x (hs (mem_closedBall_zero_iff.mpr hx))

theorem unique : UniqueDiffOn ℝ G.domain :=
  FamilyParameters.strip_unique_on (G.height_smooth.differentiableOn (by simp))
    fun _ hx => (G.height hx.le).2

theorem domain_sub : G.domain ⊆ SpatialCap.slab := by
  intro z hz
  exact ⟨⟨by linarith [(G.height hz.1.le).1,hz.2.1,G.length.2],hz.2.2⟩,mem_univ _⟩

theorem graph_mem {x : X} (hx : ‖x‖ < F.R₂) : G.graph x ∈ G.domain :=
  ⟨hx,le_rfl,(G.height hx.le).2.le⟩

theorem cap_mem {x : X} (hx : ‖x‖ < F.R₂) : (0,x) ∈ G.domain :=
  ⟨hx,(G.height hx.le).2.le,le_rfl⟩

end FamilyGeometry
end Curvature.Registration
