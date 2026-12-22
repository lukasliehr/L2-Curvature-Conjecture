import Curvature.Initial.Cap.Outer.Cutoff
import Curvature.Initial.Cap.Outer.Integration

/-!
# Completed integer Sobolev bound for the cutoff pair

Lemma `st:fd096-3:outer-integrals`. The pointwise multipliers
give the very same classical derivatives as the weak derivatives.
Use the four multi-indices through order one.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Sobolev (directional classicalGradient axis coordinateDirections)
open Angular (Sphere)
open CapArea (Frame)
open Extension.Classical (classicalPartial)
open Weighted (JetIndex)

variable {f : Pair → Output} {w : Sphere}
    (hf : ContDiffOn ℝ ∞ f Ω) {B : ℝ} (hb : 1 ≤ B) (hB : ∀ x : X, ‖fderiv ℝ ρ x‖ ≤ B)

theorem cut_zero (f : Pair → Output) (w : Sphere) (a : JetIndex 1) {x : X} (hx : x ∉ region) :
    classicalPartial a.val (cut f w) x = 0 := by
  have he : cut f w =ᶠ[𝓝 x] fun _ => 0 := by
    have hu : ‖x‖ < r₀ := lt_of_not_ge hx
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hu)] with y hy
    rw [cut,(cutoff.2.2 y).2.1 hy.le,sub_self,zero_smul]
  rw [classicalPartial,(Sobolev.directional_congr he _).eq_of_nhds]
  by_cases h : coordinateDirections a.val = []
  · rw [h]; rfl
  exact directional_zero _ _ _ h

include hf hb hB

theorem cut_partial_bound (b : Frame w) (a : JetIndex 1) (x : X) :
    ‖classicalPartial a.val (cut f w) x‖ ≤ (6+6*B) * ‖F b f x‖ := by
  have he := (Sobolev.coordinateDirections_perm (Mixed.word a.val)).length_eq
  rw [List.length_map,Mixed.multiplicity_word,Sobolev.coordinateDirections_length] at he
  have hm := he.trans_le (Sobolev.mem_indices.mp a.property)
  rw [classicalPartial,← Mixed.derivs_axis,Mixed.derivs]
  rcases hword : Mixed.word a.val with _|⟨i,_|⟨j,l⟩⟩
  · exact (cut_value hf b x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact cut_partial hf hB b x i
  · simp [hword] at hm

theorem cut_partial_L2 (b : Frame w) (a : JetIndex 1) :
    eLpNorm (classicalPartial a.val (cut f w)) 2 volume ≤
      ENNReal.ofReal (6+6*B) * eLpNorm (F b f) 2 (volume.restrict region) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurable_region]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
  by_cases hx : x ∈ region
  · rw [indicator_of_mem hx]
    exact cut_partial_bound hf hb hB b a x
  rw [indicator_of_notMem hx,cut_zero f w a hx,norm_zero,norm_zero,mul_zero]

theorem cut_bound (b : Frame w) :
    integer volume 1 (cut f w) ≤
      ENNReal.ofReal (4 * (6+6*B)) * eLpNorm (F b f) 2 (volume.restrict region) := by
  have hc : Fintype.card (JetIndex 1) = 4 := (Weighted.jetIndex_card _).trans (by decide)
  have he (a : JetIndex 1) : Weighted.derivative ⊤ a.val (cut f w) =ᵐ[volume]
      classicalPartial a.val (cut f w) := by
    simpa only [Weighted.vol_top] using! WaveAtlas.Spatial.derivative_formula
      (V := ⊤) (smooth_cut hf w).contDiffOn a.val
  rw [integer_global (smooth_cut hf w)]
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedSq,Weighted.vol_top]
  refine le_trans (b := ∑ _ : JetIndex 1, (ENNReal.ofReal (6+6*B) *
      eLpNorm (F b f) 2 (volume.restrict region))^2)
    (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ zero_le
      ((eLpNorm_congr_ae (he a)).trans_le (cut_partial_L2 hf hb hB b a)) _) ?_
  rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,mul_assoc (4:ℝ≥0∞)
      (ENNReal.ofReal _),mul_pow (4:ℝ≥0∞)]
  exact mul_le_mul_left (by norm_num : (4:ℝ≥0∞) ≤ 4^2) _

end Curvature.Initial.Cap.Outer
