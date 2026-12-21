import Curvature.Graph.Ambient.Jets
import Curvature.Measure.TestConvolution

/-!
# Product cutoffs for the local spacetime cylinders

Keep the time cutoff fixed and translate the spatial one. All
multi-index bounds come from one compactly supported profile on
four-space. Its derivatives never use a bound on the centre.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap
noncomputable section

namespace Curvature.Graph.Ambient
open Weighted (X)
open Sobolev (Domain axis directional MultiIndex coordinateDirections Hs)
open Einstein (point spacetime)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Weighted (weight weight_pos weight_ge_one)

local notation "F" => Einstein.X

open Mixed (derivs)
variable {a T : ℝ} {x y : X}

def timeSet (a : ℝ) := Icc (-(a/2)) (a/2)

def cylinder (a : ℝ) (x : X) :=
  spacetime.symm ⁻¹' (timeSet a ×ˢ ball x 2)

def timeBump (a : ℝ) : ContDiffBump (0:ℝ) :=
  if ha : 0 < a then ⟨a/3,a/2,by positivity,by linarith⟩
  else ⟨1,2,by norm_num,by norm_num⟩

def spaceBump (x : X) : ContDiffBump x := ⟨1,3/2,by norm_num,by norm_num⟩

def cutoff (a : ℝ) (x : X) (z : F) :=
  timeBump a (spacetime.symm z).1 * spaceBump x (spacetime.symm z).2

theorem cutoff_smooth (a : ℝ) (x : X) : ContDiff ℝ ∞ (cutoff a x) :=
  ((timeBump a).contDiff.comp spacetime.symm.contDiff.fst).mul
    ((spaceBump x).contDiff.comp spacetime.symm.contDiff.snd)

theorem cutoff_small (a : ℝ) (x : X) (z : F) : ‖cutoff a x z‖ ≤ 1 := by
  rw [cutoff,Real.norm_of_nonneg (mul_nonneg (timeBump a).nonneg (spaceBump x).nonneg)]
  exact mul_le_one₀ (timeBump a).le_one (spaceBump x).nonneg (spaceBump x).le_one

theorem cutoff_support (a : ℝ) (x : X) :
    tsupport (cutoff a x) ⊆ spacetime.symm ⁻¹'
      (closedBall (0:ℝ) (timeBump a).rOut ×ˢ closedBall x (3/2)) := by
  apply closure_minimal _ ((isClosed_closedBall.prod isClosed_closedBall).preimage
    spacetime.symm.continuous)
  intro z hz
  obtain ⟨ht,hy⟩ := mul_ne_zero_iff.mp (show cutoff a x z ≠ 0 from hz)
  constructor
  · rw [← (timeBump a).tsupport_eq]
    exact subset_tsupport _ ht
  · change (spacetime.symm z).2 ∈ closedBall x (spaceBump x).rOut
    rw [← (spaceBump x).tsupport_eq]
    exact subset_tsupport _ hy

theorem cutoff_compact (a : ℝ) (x : X) : HasCompactSupport (cutoff a x) :=
  (spacetime.symm.toHomeomorph.isClosedEmbedding.isCompact_preimage
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).of_isClosed_subset
      (isClosed_tsupport _) (cutoff_support a x)

theorem cutoff_subset (ha : 0 < a) (x : X) : tsupport (cutoff a x) ⊆ cylinder a x := by
  intro z hz
  obtain ⟨ht,hy⟩ := cutoff_support a x hz
  have he : (timeBump a).rOut = a/2 := by simp [timeBump,ha]
  rw [he,mem_closedBall_zero_iff,Real.norm_eq_abs,abs_le] at ht
  exact ⟨ht,closedBall_subset_ball (by norm_num : (3:ℝ)/2 < 2) hy⟩

theorem in_slab (ha : 0 < a) (x : X) : cylinder a x ⊆ openSlab a := by
  intro z hz
  have ht : z 0 ∈ Icc (-(a/2)) (a/2) := hz.1
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem near_path (ha : 0 < a) (hT : T ∈ Ioc 0 (a/4)) {t : ℝ} (ht : t ∈ Icc (-T) T)
    (hy : ‖y-x‖ ≤ 1/32) : cutoff a x =ᶠ[𝓝 (point t y)] 1 := by
  have h₁ : t ∈ ball (0:ℝ) (timeBump a).rIn := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt,show (timeBump a).rIn = a/3 by
      simp [timeBump,ha]]
    constructor <;> linarith [ht.1,ht.2,hT.2]
  have h₂ : y ∈ ball x (spaceBump x).rIn :=
    mem_ball_iff_norm.mpr (hy.trans_lt (by norm_num : (1:ℝ)/32 < 1))
  have hs : ContinuousAt (fun z : F => (spacetime.symm z).1) (point t y) :=
    spacetime.symm.continuous.fst.continuousAt
  have ht' : ContinuousAt (fun z : F => (spacetime.symm z).2) (point t y) :=
    spacetime.symm.continuous.snd.continuousAt
  have he : (spacetime.symm (point t y)).2 = y := Einstein.spacePart_point _ _
  filter_upwards [hs.eventually (isOpen_ball.mem_nhds h₁),
    ht'.eventually (isOpen_ball.mem_nhds (he.symm ▸ h₂))] with z h₁' h₂'
  rw [cutoff,(timeBump a).one_of_mem_closedBall (ball_subset_closedBall h₁'),
    (spaceBump x).one_of_mem_closedBall (ball_subset_closedBall h₂'),one_mul,Pi.one_apply]

theorem translate (a : ℝ) (x : X) :
    cutoff a x = fun z => cutoff a 0 (spacetime (0,-x) + z) := by
  funext z
  simp only [cutoff,map_add,ContinuousLinearEquiv.symm_apply_apply,Prod.fst_add,zero_add,
    Prod.snd_add]
  simp [spaceBump,ContDiffBump.apply,sub_eq_neg_add]

theorem derivative_size (a : ℝ) (α : MultiIndex 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x z, ‖derivs axis α (cutoff a x) z‖ ≤ B := by
  let w := (Mixed.word α).map axis
  have hk := Sobolev.compact_directional (cutoff_smooth a 0) (cutoff_compact a 0) w
  have hc := (Sobolev.directional_contDiff (cutoff_smooth a 0) w).continuous
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport _) from hk).exists_bound_of_continuousOn
    hc.continuousOn
  have hh (z) : ‖directional w (cutoff a 0) z‖ ≤ max 0 B := by
    by_cases hz : z ∈ tsupport (directional w (cutoff a 0))
    · exact (hB _ hz).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
      exact le_max_left _ _
  refine ⟨max 0 B,le_max_left _ _,fun x z => ?_⟩
  have he := Sobolev.directional_affine (cutoff_smooth a 0) w (spacetime (0,-x)) 1
  simp only [one_smul,one_pow,one_mul] at he
  rw [translate]
  change ‖directional w _ _‖ ≤ _
  rw [he]
  exact hh _

end Curvature.Graph.Ambient
