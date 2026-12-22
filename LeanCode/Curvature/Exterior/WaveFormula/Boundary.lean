import Curvature.Exterior.WaveFormula.Regular

/-!
# Continuity of the spatial trace up to the caps

For `st:fd094-2:wave-formula`, the Cartesian symbols use only the
first spatial derivatives of the metric. The directional derivative
and connection terms use the same normalized field on the full slice.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.WaveFormula

open Angular (Sphere Space)
open Optical.NormalData (Event)
open Optical.Slab (side)
open RicciCoordinates (Γ form)
open Initial.ConnectionTrace (bilinear)
open Sobolev (axis)

variable {Λ R R₀ S : ℝ} (d : ScaledPhase Λ R R₀ S)

local notation "D" => side (Icc 0 S) Space

theorem symbol_smooth (i j l : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : Event => Γ (spatial d z.1) i j l z.2) D := by
  have hh (a b c : Fin 3) : ContDiffOn ℝ ∞ (fun z : Event =>
      RicciCoordinates.grad (spatial d z.1) z.2 a b c) D :=
    (RicciCoordinates.coord b c).contDiff.comp_contDiffOn
      ((spatial_smooth d.time.1 d.smooth_g.smooth).clm_apply
        (contDiffOn_const (c := axis a)))
  unfold Γ RicciCoordinates.G RicciCoordinates.L
  exact contDiffOn_const.mul (ContDiffOn.sum fun a _ =>
    ((RicciCoordinates.coord i a).contDiff.comp_contDiffOn (inverse_smooth d)).mul
      (((hh j l a).add (hh l j a)).sub (hh a j l)))

theorem divergence_smooth (w : Sphere) :
    ContDiffOn ℝ ∞ (fun z : Event => divergence d z.1 z.2 w) D := by
  have hN := normal_smooth d w
  have hd := spatial_smooth d.time.1 hN
  exact (ContDiffOn.sum fun i _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (hd.clm_apply (contDiffOn_const (c := axis i)))).add
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (symbol_smooth d i i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hN))

theorem coefficient_smooth (w : Sphere) :
    ContDiffOn ℝ ∞ (fun z : Event => -(b d z.1 z.2 w)⁻¹ *
      (divergence d z.1 z.2 w +
        form (k d z.1 z.2) (N d z.1 z.2 w) (N d z.1 z.2 w))) D := by
  have hN := normal_smooth d w
  exact (rate_smooth d w).neg.mul ((divergence_smooth d w).add
    (((bilinear.contDiff.comp_contDiffOn (k_smooth d)).clm_apply hN).clm_apply hN))

end Curvature.Exterior.WaveFormula
