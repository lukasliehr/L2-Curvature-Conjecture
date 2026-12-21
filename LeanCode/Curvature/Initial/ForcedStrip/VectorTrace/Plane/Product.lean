import Curvature.Initial.ForcedStrip.VectorTrace.Plane.Mixed
import Curvature.Initial.ForcedStrip.VectorTrace.Slots.Difference
import Curvature.Initial.ForcedStrip.Volume.Chart
import Curvature.Initial.ForcedStrip.VectorTrace.Regular

/-!
# Ordered partial derivatives on the entire product

Proposition 49.20, `st:initial-angular:vector-trace-prop`. The unweighted
horizontal norm is taken first and the time measure second. The ordered
Hessian differentiates with respect to the horizontal variable alone.
These derivatives have continuous restrictions even on the end leaves.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box box_unique)
open Sobolev (axis)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafH mixedH)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

theorem time_congr {f g : ℝ → ℝ≥0∞} (he : f =ᵐ[timeMeasure] g) :
    timeLp 2 f = timeLp 2 g := by
  by_cases hf : AEMeasurable f timeMeasure
  · rw [timeLp,timeLp,if_pos hf,if_pos (hf.congr he),eLpNorm_congr_ae he]
  · have hg : ¬ AEMeasurable g timeMeasure := fun hg => hf (hg.congr he.symm)
    rw [timeLp,timeLp,if_neg hf,if_neg hg]

namespace Planar
variable {E : Type*} [NormedAddCommGroup E]

private theorem square {Y Z : Type*} [MeasurableSpace Y] [ENorm Z] (μ : Measure Y) (v : Y → Z) :
    eLpNorm v 2 μ ^ 2 = ∫⁻ y, ‖v y‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := μ) (p := 2) two_ne_zero

theorem product {f : Label → E} (hf : AEStronglyMeasurable f (volume.restrict (box 2))) :
    timeLp 2 (fun s => eLpNorm (fun y => f (s,y)) 2 volume) =
      eLpNorm f 2 (volume.restrict (box 2)) := by
  rw [Volume.product] at hf ⊢
  have hm : AEMeasurable (fun s => eLpNorm (fun y => f (s,y)) 2 volume) timeMeasure := by
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    exact ((hf.enorm.pow_const _).lintegral_prod_right').pow_const _
  rw [timeLp,if_pos hm]
  apply (ENNReal.pow_right_strictMono (by decide : (2:ℕ) ≠ 0)).injective
  dsimp only
  rw [square,square,lintegral_prod _ (hf.enorm.pow_const (2:ℕ))]
  exact lintegral_congr fun s => by rw [enorm_eq_self,square]

variable [NormedSpace ℝ E]

theorem spatial {u : Label → E} (hu : ContDiffOn ℝ ∞ u (box 2)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : Label => fderiv ℝ (fun y => u (z.1,y)) z.2 (axis i)) (box 2) := by
  have hd := hu.fderivWithin (box_unique (by norm_num)) (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))
  refine (hd.clm_apply (contDiffOn_const (c := ((0:ℝ),axis i)))).congr ?_
  intro z hz
  have hm : MapsTo (fun y => (z.1,y)) univ (box 2) := fun _ h => ⟨hz.1,h⟩
  have hh := (hu.differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have he := hh.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).hasFDerivWithinAt hm
  exact DFunLike.congr_fun (he.hasFDerivAt univ_mem).fderiv (axis i)

theorem second {u : Label → E} (hu : ContDiffOn ℝ ∞ u (box 2)) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : Label => partial₂ i j (fun y => u (z.1,y)) z.2) (box 2) :=
  spatial (spatial hu j) i

end Planar

variable {F : Phase} {w : Sphere} {V : Ambient → Ambient} {c : Ambient}

theorem R_smooth (hV : Regular (F.S w) V) (c : Ambient) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : Label => R F w V c z.1 i j z.2) (box 2) :=
  Planar.second ((regular_remainder hV c).smooth.comp (F.smooth_X w)
    (fun _ hz => F.mem w hz)) i j

theorem R_coordinate (hV : Regular (F.S w) V) (c : Ambient) {s : ℝ} (hs : s ∈ times 2)
    (i j : Fin 2) (k : Fin 3) (y : Plane) :
    R F w V c s i j y k =
      partial₂ i j (F.pullScalar w (coordinate (V - fun _ => c) k) s) y :=
  congrFun (Parabolic.Graph.Coefficient.directional_post
    (EuclideanSpace.proj (𝕜 := ℝ) k) (smooth_slice (regular_remainder hV c).smooth hs)
      [axis i,axis j]).symm y

namespace Fields
variable {g : Field} {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    {ε : ℝ} (H : Fields F g w V T B c ε)
include H

theorem R_symmetric {s : ℝ} (hs : s ∈ times 2) (i j : Fin 2) (y : Plane) :
    R F w V c s i j y = R F w V c s j i y := R_symm H.regular c hs i j y

theorem R_measurable (i j : Fin 2) :
    AEStronglyMeasurable (fun z : Label => R F w V c z.1 i j z.2) (volume.restrict (box 2)) :=
  (R_smooth H.regular c i j).continuousOn.aestronglyMeasurable (GraphMeasures.measurable_box 2)

theorem trace_measurable :
    AEStronglyMeasurable (fun z : Label => ∑ i, R F w V c z.1 i i z.2)
      (volume.restrict (box 2)) := by
  simp only [Fin.sum_univ_two]
  exact (H.R_measurable 0 0).add (H.R_measurable 1 1)

theorem ordered_measurable :
    AEStronglyMeasurable (fun z : Label => ∑ i, ∑ j, ‖R F w V c z.1 i j z.2‖)
      (volume.restrict (box 2)) := by
  simp only [Fin.sum_univ_two]
  exact ((H.R_measurable 0 0).norm.add (H.R_measurable 0 1).norm).add
    ((H.R_measurable 1 0).norm.add (H.R_measurable 1 1).norm)

theorem lower_component (k : Fin 3) :
    mixedH F w 2 2 (coordinate (V - fun _ => c) k) ≤
      mixedH F w 2 0 (coordinate (V - fun _ => c) k) +
      eLpNorm (fun z : Label => ∑ i, R F w V c z.1 i i z.2) 2 (volume.restrict (box 2)) := by
  let φ := coordinate (V - fun _ => c) k
  let u := fun z : Label => ∑ i, R F w V c z.1 i i z.2
  have hφ : Regular (F.S w) φ := regular_component (regular_remainder H.regular c) k
  refine (mixed_lower hφ (H.path k)).trans (add_le_add ?_ ?_)
  · obtain ⟨p,hc,hr⟩ := H.path k
    rw [mixed_eq (by norm_num) hc.continuousOn hr]
    exact le_of_eq (timeLp_enorm (Trace.base.continuous.comp_continuousOn hc.continuousOn)
      fun s hs => Planar.value_norm (Norms.physical ((hr s hs).lower (by norm_num : (0:ℝ) ≤ 3))))
  · have hm : AEStronglyMeasurable (fun z => u z k) (volume.restrict (box 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable H.trace_measurable
    have he : timeLp 2 (fun s => eLpNorm (laplacian (F.pullScalar w φ s)) 2 volume) =
        eLpNorm (fun z => u z k) 2 (volume.restrict (box 2)) := by
      rw [← Planar.product hm]
      have ht : (fun s => eLpNorm (laplacian (F.pullScalar w φ s)) 2 volume) =ᵐ[timeMeasure]
          (fun s => eLpNorm (fun y => u (s,y) k) 2 volume) := by
        filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
          with s hs
        refine eLpNorm_congr_ae (.of_forall fun y => ?_)
        simp only [laplacian,u,Fin.sum_univ_two,PiLp.add_apply,R_coordinate H.regular c hs,φ]
      exact time_congr ht
    exact he.le.trans (eLpNorm_mono fun z => PiLp.norm_apply_le (u z) k)

end Fields
end Curvature.Initial.ForcedStrip.VectorTrace
