import Curvature.Exterior.Column.Maps
import Curvature.Exterior.Column.Scaled
import Curvature.Exterior.Column.Reflected.Geometry
import Curvature.Registration.Scalar.Flow.Basic

/-!
# Undoing the physical column dilation

For `st:fd094-1:comparison`, translation and positive scaling send
the open spatial ball to the unit ball. The time interval is closed
and both time faces are included in the pullback.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column.Unscale

open Einstein (X SpatialVector Sym point spacePart metric)
open Einstein.BottomConstraints (domain Data mem_domain)
open Reflected (C D model)
open Scaled (scale)

def back (ρ : ℝ) (p : SpatialVector) (z : X) := ρ⁻¹ • (z - point 0 p)

def chart (ρ : ℝ) (p : SpatialVector) (F : X → X) := C ρ p ∘ F ∘ back ρ p

theorem smooth (ρ : ℝ) (p : SpatialVector) : ContDiff ℝ ∞ (back ρ p) :=
  (contDiff_id.sub contDiff_const).const_smul _

theorem derivative (ρ : ℝ) (p : SpatialVector) (z : X) :
    HasFDerivAt (back ρ p) (ρ⁻¹ • ContinuousLinearMap.id ℝ X) z :=
  ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (point 0 p)).const_smul ρ⁻¹

theorem event (ρ : ℝ) (p : SpatialVector) (z : X) :
    back ρ p z = point (z 0 / ρ) (ρ⁻¹ • (spacePart z-p)) := by
  apply PiLp.ext
  intro i
  cases i using Fin.cases <;> simp [back,spacePart,div_eq_inv_mul]

variable {f : Fields} {ρ : ℝ} {p x : SpatialVector} {G : X → Sym 4}
    {F : X → X} {z : X} (hρ : 0 < ρ)

include hρ

theorem spatial (hx : x ∈ ball p ρ) : ρ⁻¹ • (x-p) ∈ ball (0:SpatialVector) 1 := by
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
    inv_mul_lt_iff₀ hρ,mul_one]
  exact mem_ball_iff_norm.mp hx

theorem maps (f : Fields) (p : SpatialVector) :
    MapsTo (back ρ p) (domain f.S (ball p ρ)) (domain (f.scaled (16*ρ) p).S (ball 0 1)) := by
  intro z hz
  rw [event,mem_domain]
  refine ⟨?_,spatial hρ hz.2⟩
  change z 0 / ρ ∈ Icc 0 (f.S / lengthScale (16*ρ))
  rw [scale]
  exact ⟨div_nonneg hz.1.1 hρ.le,div_le_div_of_nonneg_right hz.1.2 hρ.le⟩

theorem undo (p : SpatialVector) (z : X) : placement (16*ρ) p (back ρ p z) = z := by
  rw [placement,scale,back,smul_inv_smul₀ hρ.ne',add_sub_cancel]

theorem metric_value (f : Fields) (p : SpatialVector) (z : X) :
    (f.scaled (16*ρ) p).spacetime (back ρ p z) = f.spacetime z := by
  change f.spacetime (placement (16*ρ) p (back ρ p z)) = _
  rw [undo hρ]

theorem normal_value (f : Fields) (p : SpatialVector) (z : X) :
    (f.scaled (16*ρ) p).T (back ρ p z) = f.T z := by
  change f.T (placement (16*ρ) p (back ρ p z)) = _
  rw [undo hρ]

variable (h : UnitMap (f.scaled (16*ρ) p) (model ρ p G) F)
include h

theorem bottom (hx : x ∈ ball p ρ) : chart ρ p F (point 0 x) = point 0 x := by
  rw [chart,Function.comp_apply,Function.comp_apply,event,Einstein.point_time,zero_div,
    Einstein.spacePart_point,h.bottom _ (spatial hρ hx),Reflected.C_point,mul_zero,
    smul_inv_smul₀ hρ.ne',add_sub_cancel]

theorem extension (hz : z ∈ domain f.S (ball p ρ)) :
    Coarea.ExtendsAt ∞ (domain f.S (ball p ρ)) z (chart ρ p F) := by
  obtain ⟨g,U,ho,hm,hg,he⟩ := h.extendsAt _ (maps hρ f p hz)
  exact ⟨C ρ p ∘ g ∘ back ρ p,_,ho.preimage (smooth ρ p).continuous,hm,
    (Reflected.C_smooth ρ p).comp_contDiffOn
      (hg.comp (smooth ρ p).contDiffOn (mapsTo_preimage _ _)),
    fun _ hy => congrArg (C ρ p) (he ⟨maps hρ f p hy.1,hy.2⟩)⟩

end Curvature.Exterior.Column.Unscale
