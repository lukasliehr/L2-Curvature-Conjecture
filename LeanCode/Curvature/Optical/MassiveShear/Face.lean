import Curvature.Analysis.MatrixEstimates
import Curvature.Optical.Hodge.Setting
import Curvature.Optical.MassiveShear.Geometry

/-!
# The faces of the prepared family

For `st:a19-massive-shear:setting`. A face `H_{v,ω}` is the level `{u = v}` in the slab, that is
the level `-v` of the signed phase. Its chart is a smooth diffeomorphism from `[0,S] × ℝ²` which
preserves time and carries `∂_t` to `nL`. The frame is parallel along `nL`, starts from the
positive inverse square root of the cap metric and is positive with `(T,N)`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
  MatrixOrder
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry
open Angular (Sphere Space)
open Sharp (X)
open Sharp.Frame (Basis₂ basis)

/-- A smooth chart of the whole face `{u = v}` at the angle θ, with smooth inverse, which
preserves time and carries `∂_t` to `nL`. -/
structure Chart {S : ℝ} (G : Geometry S) (v : ℝ) (θ : Sphere) where
  x : ℝ × X → Space
  P : Transported (G.closed θ) univ x (-v)
  whole : BijOn P.Φ (ClosedData.cylinder 0 S X) {p ∈ (G.closed θ).domain | (G.closed θ).U p = -v}
  inverse : ∀ ρ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space, ∀ z ∈ ClosedData.cylinder 0 S X, x z ∈ ρ.source →
    ∃ (Y : ℝ × Space → X) (W : Set (ℝ × Space)), IsOpen W ∧ P.ΦIn ρ z ∈ W ∧
      ContDiffOn ℝ ∞ Y W ∧
      ∀ y ∈ ClosedData.cylinder 0 S X, x y ∈ ρ.source → P.ΦIn ρ y ∈ W → Y (P.ΦIn ρ y) = y.2

namespace Chart

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (C : Chart G v θ)

/-- The transported geometry of the face. -/
def geometry : Hodge.Geometry S Space Space where
  time := G.time
  d := G.closed θ
  o := G.orientation θ
  direction := θ
  label := -v
  x := C.x
  P := C.P
  whole := C.whole
  inverse := C.inverse

/-- The chart is a bijection onto the face `{u = v}`. -/
theorem bijective : BijOn (fun z : ℝ × X => (z.1,C.x z)) (ClosedData.cylinder 0 S X)
    {p : ℝ × Space | p.1 ∈ Icc 0 S ∧ G.phase.u (p.1,p.2,θ) = v} := by
  have h := C.whole
  have hd : (G.closed θ).domain = _ :=
    G.phase.closed_domain (mem_univ θ) G.pos rfl G.vacuum G.maximal
  have he : {p ∈ (G.closed θ).domain | (G.closed θ).U p = -v} =
      {p : ℝ × Space | p.1 ∈ Icc 0 S ∧ G.phase.u (p.1,p.2,θ) = v} := by
    ext p
    rw [hd]
    exact ⟨fun h => ⟨h.1.1,neg_injective h.2⟩,fun h => ⟨⟨h.1,mem_univ _⟩,congrArg Neg.neg h.2⟩⟩
  rwa [he] at h

end Chart

/-- A face of the family with its positive parallel frame. -/
structure Face {S : ℝ} (G : Geometry S) (v : ℝ) (θ : Sphere) extends Chart G v θ where
  e : ℝ → X → Basis₂
  parallel : Hodge.Parallel toChart.geometry e
  initial : ∀ y, Tensor.transition (e 0 y) basis = CFC.sqrt (toChart.geometry.gram (0,y))⁻¹
  positive : ∀ t ∈ Icc 0 S, ∀ y, 0 < (Tensor.transition (e t y) basis).det
  oriented : ∀ z, ∀ hz : z ∈ ClosedData.cylinder 0 S X, let p := toChart.geometry.Φ z
    (G.closed θ).volume (G.orientation θ) p (toChart.geometry.mem hz)
      ![(G.closed θ).T p,(G.closed θ).V p,(0,toChart.geometry.Z z (e z.1 z.2 0)),
        (0,toChart.geometry.Z z (e z.1 z.2 1))] = 1

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ)

/-- The face as a framed transported geometry. -/
def setting : Hodge.Setting S Space Space where
  toGeometry := F.geometry
  e := F.e
  parallel := F.parallel
  positive := F.positive
  oriented := F.oriented

/-- The point of the slab with the coordinates `(t,y)`. -/
def Φ (z : ℝ × X) : ℝ × Space := (z.1,F.x z)

theorem setting_Φ (z : ℝ × X) : F.setting.Φ z = F.Φ z := rfl

/-- The parallel screen frame as spacetime vectors. -/
def E (z : ℝ × X) (i : Fin 2) : ℝ × Space := (0,F.setting.Z z (F.e z.1 z.2 i))

end Face
end Curvature.Optical.MassiveShear
