import Curvature.Optical.ParallelFrame.Covariant.Lengths

/-!
# Ray estimates apply to the actual section one-forms

For `st:fd096-1:frame-covariant`, pair the differentiated
covector with its raised value. The comparison factor on the
spatial derivative comes from the differentiating direction alone.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X)
open Sharp.Frame (basis SlabField)
open Tensor (oneFormEquiv)
open SectionCurl.Commutator (read raised square covector timeOne gradOne D_time D_space read_smooth)
open ClosedData (cylinder)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}
    {ξ : SlabField 0 1}

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "D" => ClosedData.cylinder 0 s X

theorem square_smooth (hξ : Sharp.Frame.Smooth s ξ) :
    ContDiffOn ℝ ∞ (fun z => H.length ξ z ^ 2) D :=
  (H.transport.commutator_metric.square_smooth (ξ := read ξ) (read_smooth hξ)).congr
    (fun _ hz => H.square_one hz ξ)

theorem one_continuous (hξ : Sharp.Frame.Smooth s ξ) : ContinuousOn (H.length ξ) D :=
  (H.square_smooth hξ).continuousOn.sqrt.congr
    fun _ _ => (Real.sqrt_sq (H.length_nonneg _ _)).symm

theorem time_continuous (hξ : Sharp.Frame.Smooth s ξ) : ContinuousOn (H.length (H.Dt ξ)) D := by
  have he : ContDiffOn ℝ ∞ (read (H.Dt ξ)) D := by
    refine (H.transport.commutator_metric.timeOne_smooth (ξ := read ξ) (read_smooth hξ)).congr ?_
    intro z hz
    exact ContinuousLinearMap.ext (H.time_one_eq hξ hz)
  have hc := H.transport.commutator_metric.square_smooth he
  refine hc.continuousOn.sqrt.congr ?_
  intro z hz
  exact (Real.sqrt_sq (H.length_nonneg _ _)).symm.trans (congrArg Real.sqrt (H.square_one hz _))

theorem spatial_continuous (hξ : Sharp.Frame.Smooth s ξ) :
    ContinuousOn (H.length (H.gradient ξ)) D := by
  let f (z : ℝ × X) i j :=
    gradOne J H.γ (read ξ) z (H.frame z.1 z.2 i) (H.frame z.1 z.2 j)
  have hf (i j) : ContinuousOn (fun z => f z i j) D :=
    (((H.transport.commutator_metric.gradOne_smooth (ξ := read ξ) (read_smooth hξ)).clm_apply
      (H.frame_smooth i)).clm_apply (H.frame_smooth j)).continuousOn
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ => (hf i j).pow 2).sqrt.congr ?_
  intro z hz
  have he := ParallelFrame.length_sq (H.evolution.orthogonal hz.1 z.2) (H.gradient ξ z)
  simp only [H.grad_one_eq hξ hz] at he
  exact (Real.sqrt_sq (H.length_nonneg _ _)).symm.trans (congrArg Real.sqrt he)

theorem time_length (hξ : Sharp.Frame.Smooth s ξ) (hz : z ∈ D) :
    |RaySup.dt s (fun q => H.length ξ q ^ 2) z| ≤
      2 * H.length ξ z * H.length (H.Dt ξ) z := by
  have he : EqOn (fun t => H.length ξ (t,z.2) ^ 2)
      (fun t => square H.γ (read ξ) (t,z.2)) (Icc 0 s) :=
    fun _ ht => H.square_one (ClosedData.mem ht) ξ
  have hd := D_time (H.transport.commutator_metric.square_smooth
    (ξ := read ξ) (read_smooth hξ)) (z := z) hz
  rw [H.transport.commutator_metric.square_time (read_smooth hξ) hz] at hd
  unfold RaySup.dt
  erw [derivWithin_congr he (he hz.1),hd.derivWithin ((J).uniqueDiff _ hz.1),
    ← H.time_one_eq hξ hz,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  have hb := H.one_le_length hz (H.Dt ξ) (raised H.γ (read ξ) z)
  rw [H.dual_length hz,Real.sqrt_sq (H.length_nonneg _ _),mul_comm] at hb
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem spatial_length (hξ : Sharp.Frame.Smooth s ξ) {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    ‖fderiv ℝ (fun y => H.length ξ (t,y)^2) x‖ ≤
      2 * H.length ξ (t,x) * (√Λ * H.length (H.gradient ξ) (t,x)) := by
  have hz : (t,x) ∈ D := ClosedData.mem ht
  have hi := H.length_nonneg ξ (t,x)
  have hg := H.length_nonneg (H.gradient ξ) (t,x)
  have hf : (fun y => H.length ξ (t,y)^2) =
      SectionCurl.Commutator.slice (square H.γ (read ξ)) t :=
    funext fun _ => H.square_one (ClosedData.mem ht) ξ
  have hΛ := H.one_le
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [hf,← D_space (H.transport.commutator_metric.square_smooth
    (ξ := read ξ) (read_smooth hξ)) hz v,H.transport.commutator_metric.square_space
    (read_smooth hξ) hz,← H.grad_one_eq hξ hz,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  let L := raised H.γ (read ξ) (t,x)
  have hh : |bilinear (H.gradient ξ (t,x)) v L| ≤
      H.length (H.gradient ξ) (t,x) * (√Λ * ‖v‖ * H.length ξ (t,x)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (zero_le_one.trans hΛ)]
    have he := ParallelFrame.slot_sq (H.evolution.orthogonal ht x) (H.gradient ξ (t,x)) v L
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have he' : (H.P t).g x L L = H.length ξ (t,x)^2 := by
      rw [H.P_g ht x]
      exact H.dual_length hz ξ
    rw [he']
    exact mul_le_mul_of_nonneg_right ((H.P t).bounds x v).2 (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem ray_control (hξ : Sharp.Frame.Smooth s ξ) :
    RaySup.Control s Λ (H.length ξ) (H.length (H.Dt ξ)) (H.length (H.gradient ξ)) :=
  ⟨⟨H.time.1,fun _ _ => H.length_nonneg _ _,fun _ _ => H.length_nonneg _ _,
    H.one_continuous hξ,H.time_continuous hξ,(H.square_smooth hξ).of_le (by simp),
    fun _ hz => H.time_length hξ hz⟩,
    H.one_le,H.spatial_continuous hξ,fun _ _ => H.length_nonneg _ _,
    fun _ ht => H.spatial_length hξ ht⟩

end Curvature.Optical.BroadFace
