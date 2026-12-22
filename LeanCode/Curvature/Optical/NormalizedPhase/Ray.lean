import Curvature.Optical.NormalizedPhase.GramEquation
import Curvature.Optical.NormalizedPhase.PrefixIntegral
import Curvature.Optical.NormalizedPhase.ScalarGram
import Curvature.Optical.NormalizedPhase.Velocity

/-!
# Fields along a ray

Preparation for `st:fd119-1:ray-bounds`. Along an integral curve of nV the time derivative
of a smooth field is n times its derivative along L. A field whose derivative is bounded by
`cN(H₁+H₂)` changes by at most `2ch` on a prefix. The scalar polarization is included.
-/

open Filter Set Manifold MeasureTheory
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
open scoped RealInnerProductSpace ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space ChartPlane planeAt)
open NormalData (Event Family Model)
open Dispersive (angularD angularD_comp)
open Chart (Form Lin)

section Real

/-- The increment is bounded by the integral of a continuous bound of the derivative. -/
theorem increment_le {t : ℝ} (ht : 0 ≤ t) {f D A : ℝ → ℝ}
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (D s) (Icc 0 t) s)
    (hD : ContinuousOn D (Icc 0 t)) (hA : ContinuousOn A (Icc 0 t))
    (h : ∀ s ∈ Icc 0 t, |D s| ≤ A s) : |f t - f 0| ≤ ∫ s in (0:ℝ)..t, A s := by
  have he : ∫ s in (0:ℝ)..t, D s = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (hD.intervalIntegrable_of_Icc ht)
  rw [← he,← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le ht
    (.of_forall fun s hs => h s (Ioc_subset_Icc_self hs)) (hA.intervalIntegrable_of_Icc ht)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A diagonal bound of a symmetric form holds with the same constant for all pairs. -/
theorem polarize {B : X → X → ℝ} {c : ℝ}
    (hs : ∀ (r s : ℝ) v w, B (r•v+s•w) (r•v+s•w) = r^2 * B v v + 2*r*s * B v w + s^2 * B w w)
    (hd : ∀ v, |B v v| ≤ c * ‖v‖^2) (v w : X) : |B v w| ≤ c * ‖v‖ * ‖w‖ := by
  have hz {v w : X} (hv : v = 0 ∨ w = 0) : B v w = 0 := by
    have h1 := hs 1 1 v w
    have h0 : B 0 0 = 0 := by simpa using hd 0
    rcases hv with rfl | rfl <;> simp only [smul_zero,one_smul,zero_add,add_zero,h0] at h1 <;>
      linarith
  rcases eq_or_ne v 0 with rfl | hv
  · simp [hz]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [hz]
  have ha := norm_pos_iff.mpr hv
  have hb := norm_pos_iff.mpr hw
  have h1 := hs ‖w‖ ‖v‖ v w
  have h2 := hs ‖w‖ (-‖v‖) v w
  have hl := parallelogram_law_with_norm ℝ (‖w‖•v) (‖v‖•w)
  rw [norm_smul,norm_smul,norm_norm,norm_norm] at hl
  have hp := hd (‖w‖•v+‖v‖•w)
  have hm := hd (‖w‖•v+(-‖v‖)•w)
  rw [neg_smul,← sub_eq_add_neg] at hm h2
  have h4 : 4*(‖w‖*‖v‖) * B v w = B (‖w‖•v+‖v‖•w) (‖w‖•v+‖v‖•w) -
      B (‖w‖•v-‖v‖•w) (‖w‖•v-‖v‖•w) := by rw [h1,h2]; ring
  have h5 : |4*(‖w‖*‖v‖) * B v w| ≤ 4*(‖w‖*‖v‖) * (c*‖v‖*‖w‖) := by
    rw [h4]
    refine ((abs_sub _ _).trans (add_le_add hp hm)).trans (le_of_eq ?_)
    rw [← mul_add]
    linear_combination c * hl
  rw [abs_mul,abs_of_pos (by positivity : 0 < 4*(‖w‖*‖v‖))] at h5
  exact le_of_mul_le_mul_left h5 (by positivity)

end Real

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}

/-- The ray through x₀ at time zero. -/
def ray (F : Event → Space) (x₀ : Space) (s : ℝ) : Event := (s,F (s,x₀))

section Ray

variable {θ : Sphere} {F G : Event → Space} (hF : PrefixFlow I (P.velocity U θ) F G) (x₀ : Space)
    {t : ℝ}

omit P U in
theorem ray_mem (P : Product τ m I) (F : Event → Space) (ht : t ∈ I) : ray F x₀ t ∈ P.slab :=
  ⟨ht,mem_univ _⟩

omit P U in
theorem prefix_subset (P : Product τ m I) (ht : t ∈ I) : 0 ≤ t ∧ Icc 0 t ⊆ I := by
  obtain h | h := P.interval <;> subst h
  · exact ⟨ht.1,Icc_subset_Icc_right ht.2⟩
  · exact ⟨ht.1,fun s hs => ⟨hs.1,hs.2.trans_lt ht.2⟩⟩

include hF

theorem ray_smooth : ContDiffOn ℝ ∞ (ray F x₀) I := contDiffOn_id.prodMk (hF.smooth.time x₀)

theorem ray_zero : ray F x₀ 0 = (0,x₀) := by rw [ray,hF.initial]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Event → W}

/-- The chain rule for nV, with the generator L. -/
theorem ray_deriv (hf : ContDiffOn ℝ ∞ f P.slab) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => f (ray F x₀ s))
      (P.n (ray F x₀ t) • P.along U (ray F x₀ t) θ f) I t := by
  have hp : ray F x₀ t ∈ P.slab := ray_mem x₀ P F ht
  have hd := hF.total ht x₀ (hf.differentiableOn (by simp) _ hp)
  refine hd.congr_deriv ?_
  change fderivWithin ℝ f P.slab (ray F x₀ t) (1,P.velocity U θ (ray F x₀ t)) = _
  rw [Phase.generator_velocity θ hp,map_smul]
  rfl

omit [NormedSpace ℝ W] in
theorem ray_continuous (hf : ContinuousOn f P.slab) :
    ContinuousOn (fun s => f (ray F x₀ s)) I :=
  hf.comp (ray_smooth hF x₀).continuousOn fun _ hs => ray_mem x₀ P F hs

theorem ray_continuous_norm {H : Event → Sphere → ℝ}
    (hH : ContinuousOn (fun z : Event × Sphere => H z.1 z.2) (P.slab ×ˢ univ)) :
    ContinuousOn (fun s => H (ray F x₀ s) θ) I :=
  hH.comp ((ray_smooth hF x₀).continuousOn.prodMk continuousOn_const)
    fun _ hs => ⟨ray_mem x₀ P F hs,mem_univ _⟩

theorem along_continuous (h : Phase P U) (hf : ContDiffOn ℝ ∞ f P.slab) :
    ContinuousOn (fun s => P.n (ray F x₀ s) • P.along U (ray F x₀ s) θ f) I := by
  have hd : ContinuousOn (fderivWithin ℝ f P.slab) P.slab :=
    hf.continuousOn_fderivWithin P.unique (by simp)
  have hL : ContinuousOn (fun p => P.L U p θ) P.slab := (Phase.fixed θ (h.smooth_L θ)).continuousOn
  exact ray_continuous hF x₀ (P.smooth_n_on.continuousOn.smul (hd.clm_apply hL))

end Ray

end Curvature.Optical.NormalizedPhase
