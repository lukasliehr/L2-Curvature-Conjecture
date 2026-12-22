import Curvature.Initial.CapFactor.Basic

/-!
# Borel chordal coordinates of every frequency in a closed cap
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

open Rectangular (Point box)
open CapArea (inverse right_inv inverse_mem chart_radius)
open CapIncrements (omega)

variable {ν : Sphere} (B : Caps) (b₀ : Frame ν)

def coordinates (ξ : Space) : Point :=
  (0,B.scale⁻¹ • inverse b₀ (unit ξ).val)

theorem measurable_coordinates : Measurable (coordinates B b₀) := by
  have hh : Measurable (fun ξ => (unit ξ).val) :=
    measurable_subtype_coe.comp Differentiate.unit_measurable
  have hd : Measurable (fun ξ => CapArea.height ν (unit ξ).val) :=
    ((continuous_id.inner continuous_const).measurable.comp hh)
  have hc : Measurable (fun ξ => CapArea.denominator ν (unit ξ).val) :=
    Real.continuous_sqrt.measurable.comp ((measurable_const.add hd).div_const 2)
  exact measurable_const.prodMk ((measurable_const (a := B.scale⁻¹)).fun_smul (hc.inv.fun_smul
    ((CapArea.drop b₀).continuous.measurable.comp hh)))

theorem cap_coordinates {ξ : Space} (hx : unit ξ ∈ B.cap ν) :
    coordinates B b₀ ξ ∈ box 0 1 B.c ∧ omega B b₀ (coordinates B b₀ ξ).2 = unit ξ := by
  rw [B.mem_cap] at hx
  have hn : unit ξ ≠ -ν := by
    intro he
    rw [he] at hx
    change ‖-ν.val - ν.val‖ ≤ _ at hx
    rw [← neg_add',norm_neg,← two_smul ℝ,norm_smul,norm_eq_of_mem_sphere,
      Real.norm_of_nonneg (by positivity)] at hx
    linarith only [hx,show B.c * B.scale ≤ 1/4 from B.small]
  refine ⟨⟨⟨le_rfl,by norm_num [coordinates]⟩,?_⟩,?_⟩
  · change B.scale⁻¹ • inverse b₀ (unit ξ).val ∈ closedBall (0:Plane) B.c
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.scale_pos.le),
      inv_mul_le_iff₀ B.scale_pos,← chart_radius b₀ (inverse_mem b₀ hn),right_inv b₀ hn,mul_comm]
    exact hx
  change CapArea.chart b₀ (B.scale • B.scale⁻¹ • inverse b₀ (unit ξ).val) = unit ξ
  rw [smul_inv_smul₀ B.scale_pos.ne',right_inv b₀ hn]

theorem maps (B : Caps) (s : Side B) :
    MapsTo (coordinates B (frame s.center)) s.spectral (box 0 1 B.c) :=
  fun _ h => (cap_coordinates B _ h.2).1

end Curvature.Initial.CapFactor
