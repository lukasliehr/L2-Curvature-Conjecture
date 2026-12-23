import Curvature.Optical.CapProducts.RayData
import Curvature.Optical.CapProducts.RayTransport.Coefficient
import Curvature.Optical.CapProducts.WeightedSources.Lengths

/-!
# The coefficients on the own faces

For Lemma `st:fd136-5:transport-coefficients`. On a face of an angle ω of the cap the acceleration
of the centre is bounded by `|∇ log n| + |k|` and the torsion by `|k| + b⁻¹|∇b|`. Both are used on
the own face of ω. Together with the increment of `χ` this bounds `R_{ων}` in `L²` by
`C_R η c_* δ`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation (centreAccel centreAccel_pair normalGap normalIncrement transportEnd
  transportRemainder)
open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.BufferSlab
open ClosedData (coords)
open FixedFace (vsize_nonneg vsize_smul vsize_add vsize_neg vsize_sub vsize_L vsize_N vsize_screen)
open PhaseSlab (chiV zetaV size size_nonneg vsize vsize_sq vsize_slice observer_split
  differentiable_preferred)

section Pointwise

variable {S Λ₀ : ℝ} (B : BufferSlab S Λ₀) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ ν : Sphere)
include hp

/-- The logarithmic differential of a positive smooth function on the slab. -/
theorem diff_log {f : ℝ × Space → ℝ}
    (hf : SmoothFunction (Time.Domain.closedInterval B.pos) Space f) (h0 : f p ≠ 0)
    (X : ℝ × Space) : diff (Time.Domain.closedInterval B.pos) (fun q => Real.log (f q)) p X =
      (f p)⁻¹ * diff (Time.Domain.closedInterval B.pos) f p X := by
  have h1 := differentiable_preferred (p := p) hf hp
  have h2 : Slab.coord (preferred (E := Space) p) f (coords (preferred (E := Space) p) p) = f p :=
    coord_apply (preferred_source p) f
  have h3 := fderivWithin.log h1 (by rwa [h2]) (Buffer.side_unique
    (Time.Domain.closedInterval B.pos) (coords (preferred (E := Space) p) p) ⟨hp,mem_univ _⟩)
  rw [h2] at h3
  exact DFunLike.congr_fun h3 X

/-- A spatial covector and the second form in the first slot. -/
theorem second_le (X Y : ℝ × Space) : |B.second p X Y| ≤
    B.formLength p (B.second p) * (vsize B.slab p X * vsize B.slab p Y) := by
  have h := value_le B.slab hp (two (B.second p)) ![X,Y]
  rw [Fin.prod_univ_two] at h
  exact h

theorem slice_diff_le {f : ℝ × Space → ℝ}
    (hf : SmoothFunction (Time.Domain.closedInterval B.pos) Space f) (v : Space) :
    |diff (Time.Domain.closedInterval B.pos) f p (0,v)| ≤
      B.toOpticalSlab.gradLength f p * vsize B.slab p (0,v) := by
  rw [vsize_slice B.slab hp]
  exact diff_grad_le hp hf v

/-- The acceleration of the centre is bounded by `|∇ log n| + |k|`. -/
theorem accel_le (X : ℝ × Space) : |B.slab.metric p (0,centreAccel B.phase p ν) X| ≤
    (B.toOpticalSlab.gradLength (fun q => Real.log (B.slab.n q)) p +
      B.formLength p (B.second p)) * vsize B.slab p X := by
  have h2 : B.slab.metric p (0,centreAccel B.phase p ν) X =
      B.slab.metric p (0,centreAccel B.phase p ν) (0,X.2) := by
    rw [PhaseSlab.metric_slice,PhaseSlab.metric_slice]
    ring
  have h4 := vsize_spatial_le B hp X
  rw [h2,centreAccel_pair hp,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (slice_diff_le B hp B.phase.smooth_logn X.2).trans
      (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _))
  · refine (second_le B hp (B.phase.N p ν) (0,X.2)).trans ?_
    rw [vsize_N hp (mem_univ ν),one_mul]
    exact mul_le_mul_of_nonneg_left h4 (size_nonneg _ _)

theorem proj_spatial (X : ℝ × Space) :
    B.phase.proj p θ X = ((0:ℝ),(B.phase.proj p θ X).2) ∧
      vsize B.slab p (B.phase.proj p θ X) ≤ vsize B.slab p X := by
  have hj := B.phase.laws hp (mem_univ θ)
  obtain ⟨Y,hY⟩ : ∃ Y, Y = B.phase.proj p θ X := ⟨_,rfl⟩
  have h1 : B.slab.metric p (B.slab.T p) Y = 0 := by
    rw [hY]
    exact hj.T_pair X
  have hn := B.slab.positive p.1 hp p.2
  have h2 : Y.1 = 0 := by
    have h3 := PhaseSlab.T_pair B.slab hp Y
    rw [h1] at h3
    have h4 : B.slab.n p * Y.1 = 0 := by linarith
    exact (mul_eq_zero.mp h4).resolve_left hn.ne'
  rw [← hY]
  refine ⟨Prod.ext h2 rfl,?_⟩
  rcases (vsize_nonneg B.slab (p := p) Y).eq_or_lt with h0 | h0
  · rw [← h0]
    exact vsize_nonneg _ _
  have h3 : vsize B.slab p Y ^ 2 = B.slab.metric p Y X := by
    rw [vsize_sq B.slab hp,PhaseSlab.observer_apply,h1,mul_zero,mul_zero,add_zero,hY]
    exact hj.proj_pair X X
  refine le_of_mul_le_mul_left ?_ h0
  rw [← sq,h3]
  exact (le_abs_self _).trans (metric_le B.slab hp Y X)

/-- The torsion is bounded by `|k| + b⁻¹|∇b|`. -/
theorem zetaV_le : vsize B.slab p (zetaV B.phase p θ) ≤ B.formLength p (B.second p) +
    (B.b p θ)⁻¹ * B.toOpticalSlab.gradLength (fun q => B.b q θ) p := by
  have hj := B.phase.laws hp (mem_univ θ)
  have hb := B.phase.b_pos hp (mem_univ θ)
  have hg : 0 ≤ (B.b p θ)⁻¹ * B.toOpticalSlab.gradLength (fun q => B.b q θ) p :=
    mul_nonneg (inv_pos.mpr hb).le (Real.sqrt_nonneg _)
  rw [zetaV,vsize_dual B.slab hp]
  refine covector_le B.slab hp (add_nonneg (size_nonneg _ _) hg) fun X => ?_
  obtain ⟨h1,h2⟩ := proj_spatial B hp θ X
  have h3 : (B.phase.jet p θ).zeta X = B.second p (B.phase.N p θ) (B.phase.proj p θ X) +
      (B.b p θ)⁻¹ * diff (Time.Domain.closedInterval B.pos) (fun q => B.b q θ) p
        (0,(B.phase.proj p θ X).2) := by
    rw [← h1]
    have h4 : (B.phase.jet p θ).kappa X =
        B.second p (B.phase.N p θ) (B.phase.proj p θ X) := by
      rw [h1]
      change (B.phase.jet p θ).k (B.phase.N p θ) (B.phase.proj p θ X) = _
      rw [h1]
      rfl
    rw [← h4,← diff_log B hp (PhaseSlab.joint_slab PhaseSlab.joint_b (mem_univ θ)) hb.ne']
    rfl
  rw [h3,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (second_le B hp _ _).trans ?_
    rw [vsize_N hp (mem_univ θ),one_mul]
    exact mul_le_mul_of_nonneg_left h2 (size_nonneg _ _)
  · rw [abs_mul,abs_of_pos (inv_pos.mpr hb),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hb).le
    refine (slice_diff_le B hp (PhaseSlab.joint_slab PhaseSlab.joint_b (mem_univ θ)) _).trans ?_
    rw [← h1]
    exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)

/-- The increment of the normals as a spacetime vector. -/
theorem gap_length : vsize B.slab p (normalGap B.phase θ ν p) =
    B.slab.length p (B.N p θ - B.N p ν) := by
  rw [← vsize_slice B.slab hp]
  exact congrArg (vsize B.slab p) (Prod.ext (sub_zero _) rfl)

/-- The pointwise bound of the remainder `R_{θν}`. -/
theorem remainder_le {Λ s : ℝ} (hs : vsize B.slab p (normalGap B.phase θ ν p) ≤ s) :
    vsize B.slab p (transportRemainder B.phase Λ θ ν p) ≤ √Λ *
      (B.formLength p (B.chi θ p - B.chi ν p) * s +
        (B.toOpticalSlab.gradLength (fun q => Real.log (B.slab.n q)) p +
          B.formLength p (B.second p)) * s^2 +
        1/2 * s^2 * (B.formLength p (B.second p) +
          (B.b p θ)⁻¹ * B.toOpticalSlab.gradLength (fun q => B.b q θ) p)) := by
  obtain ⟨hn,hn'⟩ := B.lapse p.1 hp p.2
  have hn0 : 0 ≤ B.slab.n p := by linarith
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = normalGap B.phase θ ν p := ⟨_,rfl⟩
  have h0 := vsize_nonneg B.slab (p := p) Z
  rw [← hZ] at hs
  have hs0 := h0.trans hs
  have h1 : vsize B.slab p (chiV B.phase p θ Z - chiV B.phase p ν Z) ≤
      B.formLength p (B.chi θ p - B.chi ν p) * s := by
    have h2 : chiV B.phase p θ Z - chiV B.phase p ν Z =
        B.slab.sharp p ((B.chi θ p - B.chi ν p) Z) := (map_sub _ _ _).symm
    rw [h2,vsize_dual B.slab hp]
    exact (row_size B.slab hp _ Z).trans (mul_le_mul_of_nonneg_left hs (size_nonneg _ _))
  have h2 := accel_le B hp ν Z
  have h3 : |1/2 * B.slab.metric p Z Z| ≤ 1/2 * s^2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    refine mul_le_mul_of_nonneg_left ((metric_le B.slab hp Z Z).trans ?_) (by norm_num)
    rw [sq]
    exact mul_le_mul hs hs h0 hs0
  rw [transportRemainder,← hZ,vsize_smul B.slab hp,abs_of_nonneg (mul_nonneg hn0
    (Real.sqrt_nonneg Λ))]
  refine mul_le_mul (mul_le_of_le_one_left (Real.sqrt_nonneg Λ) hn') ?_ (vsize_nonneg _ _)
    (Real.sqrt_nonneg Λ)
  refine (vsize_add B.slab hp _ _).trans (add_le_add ((vsize_add B.slab hp _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · rwa [vsize_neg B.slab hp]
  · rw [vsize_smul B.slab hp]
    refine (mul_le_mul h2 hs h0 (mul_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (size_nonneg _ _)) h0)).trans ?_
    rw [mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hs0)
      (add_nonneg (Real.sqrt_nonneg _) (size_nonneg _ _))
  · rw [vsize_smul B.slab hp]
    exact mul_le_mul h3 (zetaV_le B hp θ) (vsize_nonneg _ _) (by positivity)

end Pointwise

section Own

variable {q : FixedChoices} {S η : ℝ} (D : FixedInput q S η)

/-- The triangle inequality for finite combinations of continuous functions in the own norm. -/
theorem own_combination {ι : Type*} [Fintype ι] {f : ι → ℝ × Space → ℝ} {c K : ι → ℝ}
    {θ : Sphere} (hf : ∀ i, ContinuousOn (f i) (region S)) (hc : ∀ i, 0 ≤ c i)
    (hK : ∀ i, 0 ≤ K i)
    (h : ∀ i, D.toOpticalSlab.ownNorm 2 θ (fun p => ‖f i p‖ₑ) ≤ ENNReal.ofReal (K i)) :
    D.toOpticalSlab.ownNorm 2 θ (fun p => ‖∑ i, c i * f i p‖ₑ) ≤
      ENNReal.ofReal (∑ i, c i * K i) := by
  refine iSup_le fun v => ?_
  calc
    _ = eLpNorm (∑ i, c i • f i) 2 (PhaseSlab.face D.phase v θ) := by
      rw [eLpNorm_enorm]
      refine congrArg (fun g => eLpNorm g 2 _) (funext fun p => ?_)
      rw [Finset.sum_apply]
      rfl
    _ ≤ ∑ i, eLpNorm (c i • f i) 2 (PhaseSlab.face D.phase v θ) :=
      eLpNorm_sum_le (fun i _ => (face_measurable D (hf i) v θ).const_smul (c i)) one_le_two
    _ ≤ ∑ i, ENNReal.ofReal (c i * K i) := Finset.sum_le_sum fun i _ => by
      rw [eLpNorm_const_smul,Real.enorm_of_nonneg (hc i),ENNReal.ofReal_mul (hc i)]
      refine mul_le_mul_right (le_trans ?_ (h i)) _
      rw [← eLpNorm_enorm]
      exact le_iSup (fun v => eLpNorm (fun p => ‖f i p‖ₑ) 2 (PhaseSlab.face D.phase v θ)) v
    _ = _ := (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hc i) (hK i)).symm

end Own

end Curvature.Optical.CapProducts
