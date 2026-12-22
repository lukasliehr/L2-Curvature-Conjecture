import Curvature.Exterior.Column.Unscale.Isometry
import Curvature.Exterior.Column.Unscale.Motion

/-!
# A comparison map on an entire spatial column

Step 2 of `st:fd094-1:comparison`. The two affine changes return
the reflected unit-scale isometry to the original coordinates.
The model cylinder controls the upper time and spatial range.
Monotonicity from the bottom cap puts the image on the required
side of time zero.
-/

open Filter Metric Set
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym point spacePart metric)
open Einstein.BottomConstraints (domain Data mem_domain)
open Reflected (model)
open Unscale (chart)

variable {f : Fields} {ρ τ : ℝ} {p : SpatialVector} {G : X → Sym 4} {F : X → X}
    (d : Data f.S univ f.n f.g) (hl : ∀ z ∈ domain f.S univ, f.n z ≤ 1)
    (hρ : ρ ∈ Ioc (0:ℝ) (min (1/32) (τ/4))) (hp : p ∈ ball (0:SpatialVector) (1/2))
    (h : UnitMap (f.scaled (16*ρ) p) (model ρ p G) F)

include d hρ hp h

theorem Unscale.into : MapsTo (chart ρ p F) (domain f.S (ball p ρ)) (target τ) := by
  intro z hz
  have hh := Reflected.image hρ hp (h.into (Unscale.maps hρ.1 f p hz))
  refine ⟨⟨?_,hh.1.2⟩,hh.2⟩
  have hm := Unscale.strict_time d (Unscale.isometry d hρ.1 h) hz.2
    (fun _ hx => Unscale.close d hρ.1 h hx)
  have he := hm.monotoneOn (left_mem_Icc.mpr d.duration.le) hz.1 hz.1.1
  simpa only [Unscale.bottom hρ.1 h hz.2,Einstein.point_time,Einstein.point_spacePart] using he

include hl

theorem unscaled_piece : Piece f (ball p ρ) (metric G) τ (chart ρ p F) := by
  have hi := Unscale.isometry d hρ.1 h
  have hv := fun z (hz : z ∈ domain f.S (ball p ρ)) => Unscale.close d hρ.1 h hz
  refine ⟨hi,Unscale.into d hρ hp h,fun _ hx => Unscale.bottom hρ.1 h hx,
    fun _ hx => Unscale.initial d hρ.1 h hx,fun _ hz => (Unscale.speed (hv _ hz)).2,?_⟩
  intro z hz
  have hm := Unscale.move d hi hz.2 hv hl (Unscale.bottom hρ.1 h hz.2) hz.1
  rwa [Einstein.point_spacePart] at hm

theorem unscale : ∃ Z, Piece f (ball p ρ) (metric G) τ Z :=
  ⟨_,unscaled_piece d hl hρ hp h⟩

end Curvature.Exterior.Column
