import Curvature.Parabolic.HeatInverse
import Curvature.Parabolic.Background
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Translating a smooth path into the energy space

For `st:strip:planar-heat` the Sobolev lift and velocity are
continuous on the closed interval. Their translated L² classes
use the open interval. The trace and the primitive identity use
every time, including the two endpoints.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.PlanarHeat
open Parabolic
open Parabolic.Energy (μ Times Square start path velocity)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

abbrev I (r : ℝ) := Icc (-2:ℝ) r
def shift (t : ℝ) := t - 2
def measure (r : ℝ) := (volume : Measure ℝ).restrict (I r)

variable {r : ℝ}

theorem shift_maps : MapsTo shift (Times (r+2)) (I r) :=
  fun _ h => ⟨by unfold shift; linarith [h.1],by unfold shift; linarith [h.2]⟩

theorem shift_volume (r : ℝ) : MeasurePreserving shift (μ (r+2)) (measure r) := by
  have he : shift ⁻¹' Ioo (-2) r = Ioo 0 (r+2) := by
    ext x; simp only [mem_preimage,mem_Ioo,shift]; constructor <;> rintro ⟨h,h'⟩ <;>
      constructor <;> linarith
  have h := (measurePreserving_sub_right volume (2:ℝ)).restrict_preimage
    (measurableSet_Ioo (a := (-2:ℝ)) (b := r))
  unfold μ measure I
  rw [← he,← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (-2:ℝ)) (b := r))]
  exact h

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ → E}

def l2 (r : ℝ) (p : ℝ → E) := (eLpNorm p 2 (measure r)).toReal
def sup (r : ℝ) (p : ℝ → E) := ⨆ t : I r, ‖p t‖

theorem mem (hp : ContinuousOn p (I r)) : MemLp p 2 (measure r) :=
  Sobolev.memLp_two_of_continuousOn hp Subset.rfl isCompact_Icc

def translated (hp : ContinuousOn p (I r)) : Square (r+2) E :=
  ((mem hp).comp_measurePreserving (shift_volume r)).toLp _

theorem translated_ae (hp : ContinuousOn p (I r)) :
    ⇑(translated hp) =ᵐ[μ (r+2)] p ∘ shift :=
  ((mem hp).comp_measurePreserving (shift_volume r)).coeFn_toLp

theorem translated_norm (v : Square (r+2) E) (hp : ContinuousOn p (I r))
    (hv : ⇑v =ᵐ[μ (r+2)] p ∘ shift) : ‖v‖ = l2 r p := by
  rw [Lp.norm_def,eLpNorm_congr_ae hv,eLpNorm_comp_measurePreserving (mem hp).1
    (shift_volume r)]
  rfl

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    {i : Y →L[𝕜] X} {j : Z →L[𝕜] Y} {A : Z →L[𝕜] X}
    {u : ℝ → Z} {v : ℝ → X}

def energy (r : ℝ) (j : Z →L[𝕜] Y) (u : ℝ → Z) (v : ℝ → X) :=
  sup r (j ∘ u) + (l2 r u + l2 r v)

theorem triple (ht : 0 < r+2) (hu : ContinuousOn u (I r)) (hv : ContinuousOn v (I r))
    (h₀ : u (-2) = 0)
    (hd : ∀ t ∈ I r, HasDerivWithinAt (i ∘ j ∘ u) (v t) (I r) t) :
    ∃ w : Energy.zero ht i j, (∀ t : Times (r+2), path w.val t = j (u (shift t))) ∧
      Energy.lift w.val = translated hu ∧ velocity w.val = translated hv := by
  have hs : ContinuousOn shift (Times (r+2)) := (continuous_id.sub continuous_const).continuousOn
  have hc := hu.comp hs shift_maps
  let z : C(Times (r+2),Y) := ⟨_,(j.continuous.comp_continuousOn hc).restrict⟩
  let W : Energy.Triple (r+2) X Y Z := WithLp.toLp 1 (z,WithLp.toLp 1 (translated hu,translated hv))
  have hz : z (start ht) = 0 := by
    change j (u (0-2)) = 0
    rw [zero_sub,h₀,map_zero]
  have hw : W ∈ Energy.space ht i j := by
    constructor
    · change ∀ᵐ t ∂μ (r+2), ∀ ht : t ∈ Times (r+2), j (translated hu t) = z ⟨t,ht⟩
      filter_upwards [translated_ae hu] with t he _
      rw [he]; rfl
    intro t
    change i (z t) = i (z (start ht)) + Energy.primitive (translated hv) t
    have he (s : ℝ) (hs : s ∈ Times (r+2)) :
        HasDerivWithinAt ((i ∘ j ∘ u) ∘ shift) ((v ∘ shift) s) (Times (r+2)) s := by
      simpa only [smul_eq_mul,one_smul,Function.comp_apply] using
        (hd _ (shift_maps hs)).scomp s (((hasDerivAt_id' s).sub_const 2).hasDerivWithinAt)
          shift_maps
    have hh := integral_continuous_derivative t.property.1 (Icc_subset_Icc_right t.property.2)
      (i.continuous.comp_continuousOn (j.continuous.comp_continuousOn hc))
      (hv.comp hs shift_maps) he
    rw [intervalIntegral.integral_of_le t.property.1,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hh
    rw [Energy.primitive,integral_congr_ae ((translated_ae hv).filter_mono
      (ae_mono (Energy.measure_le t))),hh]
    exact (add_sub_cancel _ _).symm
  exact ⟨⟨⟨W,hw⟩,hz⟩,fun _ => rfl,rfl,rfl⟩

theorem estimate (M : HeatInverse.Model i j A) (hr : -2 < r) (hr' : r ≤ 2)
    (hu : ContinuousOn u (I r)) (hv : ContinuousOn v (I r)) (h₀ : u (-2) = 0)
    (hd : ∀ t ∈ I r, HasDerivWithinAt (i ∘ j ∘ u) (v t) (I r) t) :
    energy r j u v ≤ 12 * l2 r (fun t => v t + A (u t)) := by
  have ht : 0 < r+2 := by linarith
  obtain ⟨w,hw,hl,hd'⟩ := triple ht hu hv h₀ hd
  haveI : Nonempty (I r) := ⟨⟨-2,left_mem_Icc.mpr hr.le⟩⟩
  have hb : sup r (j ∘ u) ≤ ‖path w.val‖ := by
    refine ciSup_le fun t => ?_
    let s : Times (r+2) := ⟨t.val+2,by constructor <;> linarith [t.property.1,t.property.2]⟩
    have he : shift s = t := add_sub_cancel_right _ _
    rw [Function.comp_apply,← he,← hw]
    exact (path w.val).norm_coe_le_norm s
  have hf : ⇑(HeatInverse.Model.forcing w A) =ᵐ[μ (r+2)]
      (fun t => v t + A (u t)) ∘ shift := by
    unfold HeatInverse.Model.forcing HeatInverse.Model.applied
    rw [hl,hd']
    filter_upwards [Lp.coeFn_add (translated hv) (A.compLpL 2 _ (translated hu)),
      A.coeFn_compLpL (translated hu),translated_ae hu,translated_ae hv] with t h₁ h₂ h₃ h₄
    rw [h₁,Pi.add_apply,h₂,h₃,h₄]; rfl
  have hh := M.estimate w (by linarith : r+2 ≤ 4)
  change ‖w.val‖ ≤ _ at hh
  rw [Energy.norm_eq,hl,hd',translated_norm _ hu (translated_ae hu),
    translated_norm _ hv (translated_ae hv),
    translated_norm _ (hv.add (A.continuous.comp_continuousOn hu)) hf] at hh
  exact (add_le_add hb le_rfl).trans (hh.trans
    (mul_le_mul_of_nonneg_right (by norm_num) ENNReal.toReal_nonneg))

end Curvature.Initial.PlanarHeat
