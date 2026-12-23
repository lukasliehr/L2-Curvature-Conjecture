import Curvature.Optical.MassiveShear.Differentiation.Identify
import Curvature.Optical.MassiveShear.Differentiation.SplitRegular

/-!
# The split fields of localized prepared data

This completes `st:fm116-2:prepared-localization`. The split fields exist on every prepared family,
so a prepared family and a buffer input with the same slab, phase and size give localized data. The
source belongs to area `L²` on every cut, and the fields of the split are determined and jointly
continuous with all spatial and angular derivatives, the time caps included.
-/

open Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open AngularGeometry (two)
open Buffer (SliceFrame Step)
open Differentiation (Weighted region)
open Heat.Parameter (Time)
open Massive (W₂)
open NormalData (Ψ)
open NormalizedPhase (labelIso)
open Parabolic (SpatialRegular)
open PhaseSlab (chiHat)
open Sharp (X)

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {φ : Step} {S h η Λ A I₀ C R Cₑ : ℝ}

/-- Localized data of a prepared family and a buffer input on its slab, phase and size. The split
is the one of the full prepared family. -/
def Prepared.localize (D : Prepared K T prof S h η) (φ : Step)
    (comparison : D.toGeometry.Comparison Λ) (charts : comparison.base.Charts A)
    (aligned : comparison.base.Aligned (1/50) I₀) (frame : SliceFrame D.slab) (hC : 1 ≤ C)
    (hf : ⨆ t ∈ Icc 0 S, frame.total t ≤ ENNReal.ofReal (C*η)) (hR : 1 ≤ R) (hCₑ : 1 ≤ Cₑ)
    (hχ : ∀ t ∈ Icc 0 S, ∀ x, R ≤ ‖x‖ → ∀ θ,
      D.toGeometry.mag θ (fun p => two (chiHat D.phase p θ)) (t,x) ≤ Cₑ * η) :
    Localized T prof φ S h η Λ A I₀ C R Cₑ where
  toPrepared := D
  comparison := comparison
  charts := charts
  aligned := aligned
  frame := frame
  one_le_C := hC
  frame_small := hf
  one_le_R := hR
  U := D.splitX
  Z := D.splitZ
  split := D.split
  one_le_Cₑ := hCₑ
  exterior_shear := hχ

namespace Localized

variable (L : Localized T prof φ S h η Λ A I₀ C R Cₑ)

/-- The fields of localized data are the constructed fields of the split. -/
theorem fields {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    L.U p θ = L.toPrepared.splitX p θ ∧ L.Z p θ = L.toPrepared.splitZ p θ :=
  L.split.unique L.toPrepared.split hp θ

/-- The source `(0,2^{-1/2} d_P τ)` of localized data belongs to area `L²` on every cut. -/
theorem source_memLp (v : ℝ) (θ : Sphere) (t : Time S) :
    MemLp (fun y => L.toPrepared.source v θ (t.val,y)) 2 (L.toPrepared.cut v θ t).area :=
  L.toPrepared.source_memLp v θ t

/-- The fields of localized data are continuous in `(t,x,ω)` together with all spatial and angular
derivatives, in every chart of the sphere and at both time caps. -/
theorem regular {ψ : OpenPartialHomeomorph Sphere X}
    (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere) :
    SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
        (fun z => L.U (z.1,z.2.1) (ψ.symm z.2.2)) ∧
      SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
        (fun z => L.Z (z.1,z.2.1) (ψ.symm z.2.2)) :=
  L.split.spatialRegular hψ

/-- The coordinates `(u,y°)` of the shear preparation are the chart `Ψ = (u,d_ω u)` of the buffer
input in the oriented round frame of a patch. -/
theorem optical_coordinates (P : Patch) (t : ℝ) (x : Space) (ϑ : X) : L.mapA P (t,x,ϑ) =
    join (labelIso (P.a (P.ang ϑ)) (Ψ L.buffer.u t (P.ang ϑ) x)) := rfl

/-- Over a patch the fields are the values of one representative at the labels `(t,u,y,ω)` of the
point. The representative is smooth in `(v,ω,y)` with values in the continuous functions of the
time, solves the shifted block equation on every cut and has first moments. -/
theorem representative (P : Patch) (V : ℝ) : ∃ u : (ℝ × X) × X → C(Icc 0 S,W₂),
    Weighted (region (L.box P.toWindow) V) u ∧
      (∀ (t : Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W), |v| < V → ϑ ∈ interior P.K → ∀ y,
        shifted (L.exterior.plane P L.coordinates t.2 v hϑ) (fun y => u ((v,ϑ),y) t) y =
          L.labels P (L.sourceA P) (t,(v,y),ϑ)) ∧
      ∀ (t : Time S) (x : Space) (ϑ : X), ϑ ∈ interior P.K → |L.phaseA P (t.val,x,ϑ)| < V →
        L.U (t.val,x) (P.ang ϑ) = frameTwo (L.slab.metric (t.val,x))
          (fun a => (0,L.screenA P a (t.val,x,ϑ)))
            (u ((L.phaseA P (t.val,x,ϑ),ϑ),(L.mapA P (t.val,x,ϑ)).2) t) ∧
        L.Z (t.val,x) (P.ang ϑ) = frameOne (L.slab.metric (t.val,x))
          (fun a => (0,L.screenA P a (t.val,x,ϑ)))
            (u ((L.phaseA P (t.val,x,ϑ),ϑ),(L.mapA P (t.val,x,ϑ)).2) t) := by
  obtain ⟨u,hu,he⟩ := L.toPrepared.chartSolution P V
  refine ⟨u,hu,he,fun t x ϑ hk hv => ?_⟩
  obtain ⟨h₁,h₂⟩ := L.toPrepared.split_patch P t hu he hk hv
  obtain ⟨h₃,h₄⟩ := L.fields (p := (t.val,x)) t.property (P.ang ϑ)
  exact ⟨h₃.trans h₁,h₄.trans h₂⟩

end Localized

end Curvature.Optical.MassiveShear
