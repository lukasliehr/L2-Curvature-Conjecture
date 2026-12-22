import Curvature.Initial.SmoothProfile.Result
import Curvature.Initial.SmoothProfile.Fields
import Curvature.Initial.PacketSobolev

/-!
# The normalized complex symbol for a real profile

Lemma `st:scalar-assembly:selected-packet:words`. Derive background
regularity by evaluation at a fixed exterior point. Use a single
real-linear scaling map on the background and remainder, also for
each of their angular derivatives.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input Word)
open StructuredSymbol (Symbol S1 S3 gradientSize mixedSize)
open CapArea (frame)
open Sobolev (classicalGradient Gradient Hs axis)
open Optical.NormalData (plus)
open AngularChain (d)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "A" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

def normalizedCost (C : ℝ) := 64 * C

def changeScale (t : ℝ) : ℝ →L[ℝ] ℂ := t⁻¹ • Complex.ofRealCLM

theorem changeScale_apply (t y : ℝ) : changeScale t y = ((y / t : ℝ) : ℂ) := by
  rw [changeScale,smul_apply,Complex.real_smul,div_eq_inv_mul,
    Complex.ofReal_mul]
  rfl

theorem changeScale_norm {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ‖changeScale t y‖ = t⁻¹ * ‖y‖ := by
  rw [changeScale_apply,Complex.norm_real,div_eq_inv_mul,norm_mul,Real.norm_of_nonneg
    (inv_nonneg.mpr ht.le)]

theorem changeScale_angular {f : Sphere → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f)
    (t : ℝ) (w : Sphere) (v : planeAt w) :
    d (fun z => changeScale t (f z)) w v = changeScale t (d f w v) := by
  have hh := (AngularChain.extension (hf w)).differentiableAt (by simp)
  exact DFunLike.congr_fun ((changeScale t).hasFDerivAt.comp w.val hh.hasFDerivAt).fderiv v.val

namespace BoundsBeforeNormalization
variable {P : Parameters} {ε C : ℝ} {D : Input P ε} {W : Word}
    (h : BoundsBeforeNormalization D W C)

include h

theorem regular_background : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ W.background := by
  let x := (2:ℝ) • axis (0:Fin 3)
  have he : 3/2 ≤ ‖x‖ := by simp [x,norm_smul]; norm_num
  have hf : W.background = fun w => W.amplitude D plus (x,w) :=
    funext fun w => (sub_eq_zero.mp (h.off x w he)).symm
  rw [hf]
  exact h.smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem regular_remainder : ContMDiff A 𝓘(ℝ,ℝ) ∞
    (fun z : Space × Sphere => remainder D W z.1 z.2) :=
  h.smooth.sub (h.regular_background.comp contMDiff_snd)

theorem spatial_regular (w : Sphere) : ContDiff ℝ ∞ (spatial D W w) :=
  (h.smooth.comp (contMDiff_id.prodMk contMDiff_const)).contDiff

theorem dr_regular (w : Sphere) : ContDiff ℝ ∞ (dr D W w) := by
  rw [contDiff_euclidean]
  exact fun i => angular_smooth h.regular_remainder w (frame w i)

theorem dr_off (w : Sphere) (x : Space) (hx : 3/2 ≤ ‖x‖) : dr D W w x = 0 := by
  have he : remainder D W x = fun _ => 0 := funext fun z => h.off x z hx
  ext i
  simp [dr,d,he,Function.comp_def]

omit h in
theorem posV (D : Input P ε) (W : Word) : 0 < W.V ε :=
  D.small.1.trans_le (W.size D.small).1

def symbol : Symbol D.geometry.R₀ where
  background w := changeScale (W.V ε) (W.background w)
  remainder z := changeScale (W.V ε) (remainder D W z.1 z.2)
  background_regular := ((changeScale (W.V ε)).contMDiff.comp h.regular_background).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)
  joint := ((changeScale (W.V ε)).contMDiff.comp h.regular_remainder).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)
  spatial w := ((changeScale (W.V ε)).contDiff.comp
    ((h.spatial_regular w).sub (contDiff_const (c := W.background w)))).of_le
      (by exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  zero x w hx := by rw [h.off x w hx,map_zero]

theorem symbol_eq (z : Space × Sphere) :
    h.symbol.value z = changeScale (W.V ε) (W.amplitude D plus z) := by
  simp only [Symbol.value,symbol,remainder,← map_add,add_sub_cancel]

theorem symbol_smooth : ContMDiff A 𝓘(ℝ,ℂ) ∞ h.symbol.value := by
  rw [funext h.symbol_eq]
  exact (changeScale (W.V ε)).contMDiff.comp h.smooth

theorem symbol_dr (w : Sphere) (i : Fin 2) (x : Space) :
    h.symbol.dr w (frame w i) x = changeScale (W.V ε) (dr D W w x i) :=
  changeScale_angular (f := remainder D W x)
    (h.regular_remainder.comp (contMDiff_const.prodMk contMDiff_id)) _ w _

end BoundsBeforeNormalization
end Curvature.Initial.SmoothProfile
