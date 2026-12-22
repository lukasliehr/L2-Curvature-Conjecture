import Curvature.Initial.SelectedAngular.Basic
import Curvature.Initial.ForcedStrip.Angular.Collar

/-!
# Vertical integration from a common point of the affine collar
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedAngular
open Angular (Sphere planeAt)
open ForcedStrip (Phase Types Direction Datum)
open Parabolic.Graph (Field Ambient Label Plane)
open CutoffData (R U Spatial)
open Continuity (times box)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open ForcedStrip (collar collar_arc)
open scoped Interval

variable {F : Phase} {w : Sphere} {x : Ambient}

theorem incoming (F : Phase) (d : Direction w) (i : ℕ) (hx : x ∈ collar w) :
    jet (R F) w d i x = 0 := by
  have he : (fun t => R F (x,d.arc t)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 :=
    (collar_arc d hx).mono fun _ ht => sub_eq_zero.mpr (F.collar_inverse _ ht).2
  rw [jet,he.iteratedDeriv_eq]
  simp

private theorem primitive {P G : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ Ioo (-2:ℝ) 2) (hs : s ∈ Ioo (-2:ℝ) 2)
    (hz : P a = 0) (hd : ∀ t ∈ Ioo (-2:ℝ) 2, DifferentiableAt ℝ P t)
    (hG : IntegrableOn G (times 2) volume) (hpos : ∀ t ∈ times 2, 0 ≤ G t)
    (hb : ∀ t ∈ Ioo (-2:ℝ) 2, ‖deriv P t‖ ≤ G t) :
    |P s| ≤ ∫ t in times 2, G t := by
  have hi := ordConnected_Ioo.uIcc_subset ha hs
  have h₁ : Ι a s ⊆ Ioo (-2:ℝ) 2 := Ioc_subset_Icc_self.trans hi
  have h₂ : Ι a s ⊆ times 2 := h₁.trans Ioo_subset_Icc_self
  have he : ∀ᵐ t ∂volume.restrict (Ι a s), ‖deriv P t‖ ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hb t (h₁ ht)
  have hg := hG.mono_set h₂
  have ht : IntegrableOn (deriv P) (Ι a s) volume :=
    hg.mono' (measurable_deriv P).aestronglyMeasurable he
  have hx := intervalIntegral.integral_deriv_eq_sub
    (fun t ht => hd t (hi ht)) (intervalIntegrable_iff.mpr ht)
  rw [hz,sub_zero] at hx
  rw [← hx,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    ((integral_mono_ae ht.norm hg he).trans (setIntegral_mono_set hG ?_ h₂.eventuallyLE))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hpos t ht

theorem interior (F : Phase) (w : Sphere) (y : Plane) {s : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2) :
    F.X w (s,y) ∈ F.inside w := by
  have hz : (s,y) ∈ box 2 := ⟨Ioo_subset_Icc_self hs,trivial⟩
  exact ⟨F.mem w hz,(F.u_X w hz).symm ▸ hs⟩

theorem start (F : Phase) (w : Sphere) (y : Plane) :
    F.X w (-3/2,y) ∈ collar w := by
  change ⟪F.X w (-3/2,y),w.val⟫ ∈ Ioo (-2:ℝ) (-1)
  rw [F.height_X,F.flat w _ ⟨by norm_num,by norm_num⟩]
  constructor <;> norm_num

theorem vertical {P : Ambient → ℝ} (y : Plane)
    (hs : ∀ z ∈ box 2, |F.dt w z| ≤ 2)
    (hd : ∀ x ∈ F.inside w, DifferentiableAt ℝ P x)
    (hz : ∀ x ∈ collar w, P x = 0) {G : ℝ → ℝ}
    (hG : IntegrableOn G (times 2) volume) (hpos : ∀ t ∈ times 2, 0 ≤ G t)
    (hb : ∀ s ∈ Ioo (-2:ℝ) 2, ‖fderiv ℝ P (F.X w (s,y))‖ ≤ G s)
    {s : ℝ} (ht : s ∈ Ioo (-2:ℝ) 2) :
    |P (F.X w (s,y))| ≤ 2 * ∫ t in times 2, G t := by
  let L := fun t => F.X w (t,y)
  have hL (t : ℝ) (hh : t ∈ Ioo (-2:ℝ) 2) :
      HasDerivAt L (F.dt w (t,y) • w.val) t :=
    (F.time_derivative w (z := (t,y)) ⟨Ioo_subset_Icc_self hh,trivial⟩).hasDerivAt
      (Icc_mem_nhds hh.1 hh.2)
  have hP (t : ℝ) (hh : t ∈ Ioo (-2:ℝ) 2) :
      HasDerivAt (P ∘ L) (fderiv ℝ P (L t) (F.dt w (t,y) • w.val)) t :=
    (hd _ (interior F w y hh)).hasFDerivAt.comp_hasDerivAt t (hL t hh)
  rw [← integral_const_mul]
  refine primitive (P := P ∘ L) (a := -3/2) ⟨by norm_num,by norm_num⟩ ht
    (hz _ (start F w y)) (fun t hh => (hP t hh).differentiableAt)
    (hG.const_mul 2) (fun t hh => mul_nonneg (by norm_num) (hpos t hh)) ?_
  intro t hh
  rw [(hP t hh).deriv,mul_comm]
  refine ((fderiv ℝ P (L t)).le_opNorm _).trans (mul_le_mul (hb _ hh) ?_
    (norm_nonneg _) ((norm_nonneg _).trans (hb _ hh)))
  rw [norm_smul,Local.Rotation.unit,mul_one,Real.norm_eq_abs]
  exact hs _ ⟨Ioo_subset_Icc_self hh,trivial⟩

end Curvature.Initial.SelectedAngular
