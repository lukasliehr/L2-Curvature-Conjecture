import Curvature.Sharp.Frame.Example.Frame

/-!
# Bounds for the twice differentiable frame

The time-independent frame has compactly supported gradient and
the planar density is constant. These estimates and the classical
transport equation hold despite failure of third differentiability.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Real Topology ContDiff InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Frame.Example
open Heat.Plane (Comparable)
open Sobolev (axis norm_axis)
variable (C : Cutoff)

variable {K : ℝ}

def flat (hK : 1 ≤ K) : Comparable K where
  one_le := hK
  g _ := innerSL ℝ
  smooth := contDiff_const
  symm _ v w := real_inner_comm w v
  bounds _ v := by
    change K⁻¹ * ‖v‖^2 ≤ ⟪v,v⟫_ℝ ∧ ⟪v,v⟫_ℝ ≤ K * ‖v‖^2
    rw [real_inner_self_eq_norm_sq]
    exact ⟨mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hK),
      le_mul_of_one_le_left (sq_nonneg _) hK⟩

theorem flat_density (hK : 1 ≤ K) (x : X) : (flat hK).ρ x = 1 := by
  have he : (flat hK).matrix x = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change ⟪axis i,axis j⟫_ℝ = _
    simpa only [EuclideanSpace.basisFun_apply,axis] using
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal i j
  rw [Comparable.ρ,he,Matrix.det_one,Real.sqrt_one]

theorem connection (hK : 1 ≤ K) (x v w : X) : Chart.christoffel (flat hK).g x v w = 0 := by
  have hd : fderiv ℝ (flat hK).g x = 0 := fderiv_const_apply (innerSL ℝ : Chart.Form X)
  have he : Chart.koszul (0 : X →L[ℝ] Chart.Form X) v w = 0 := by
    ext z
    rw [Chart.koszul_apply]
    simp
  rw [Chart.christoffel_apply,hd,he,map_zero]

theorem frame_gradient (hK : 1 ≤ K) (x v : X) (i : Fin 2) :
    frameGradient (flat hK) (e C) x v i = fderiv ℝ (fun y => e C y i) x v := by
  rw [frameGradient,connection,add_zero]

theorem constant_off (x : X) (hx : 2 ≤ ‖x‖) (i : Fin 2) : e C x i = axis i := by
  have he : θ C x = 0 := by simp [θ,C.zero x hx]
  have hb : b C x = 1 := by simp [b,he]
  rw [e_apply]
  ext j
  fin_cases i <;> fin_cases j <;> simp [vector,axis,hb,he]

theorem length_continuous (hK : 1 ≤ K) : Continuous (frameLength (flat hK) (e C)) := by
  have hh (a i : Fin 2) :
      Continuous (fun x => frameGradient (flat hK) (e C) x (e C x a) i) := by
    simp_rw [frame_gradient]
    exact ((e_regular C i).continuous_fderiv (by norm_num)).clm_apply (e_regular C a).continuous
  exact (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ =>
    ((flat hK).smooth.continuous.clm_apply (hh a i)).clm_apply (hh a i)).sqrt

theorem length_compact (hK : 1 ≤ K) : HasCompactSupport (frameLength (flat hK) (e C)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
    (Function.support_subset_iff'.mpr ?_)
  intro x hx
  have ht : 2 < ‖x‖ := lt_of_not_ge (by simpa [mem_closedBall] using hx)
  have he (i : Fin 2) : (fun y => e C y i) =ᶠ[𝓝 x] fun _ => axis i :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds ht)).mono
      fun _ h => constant_off C _ h.le i
  have hh (i : Fin 2) : fderiv ℝ (fun y => e C y i) x = 0 :=
    (he i).fderiv_eq.trans (fderiv_const_apply _)
  simp [frameLength,frame_gradient,hh]

theorem finite : MemLp (frameLength (flat (le_refl 1)) (e C)) 4 volume :=
  (length_continuous C _).memLp_of_hasCompactSupport (length_compact C _)

theorem example_frame :
    ∃ (K : ℝ) (hK : 1 ≤ K),
      densityBound (flat hK) ∧ (∀ x, (flat hK).ρ x = 1) ∧
      (∀ i, ContDiff ℝ 2 (fun x => e C x i)) ∧
      (∀ x i j, (flat hK).g x (e C x i) (e C x j) = if i = j then 1 else 0) ∧
      (∀ t : ℝ, ∀ x i, HasDerivAt (fun _ : ℝ => e C x i) 0 t) ∧
      eLpNorm (frameLength (flat hK) (e C)) 4 volume ≤ ENNReal.ofReal K ∧
      ¬ContDiffAt ℝ 3 (fun x => e C x 0) 0 := by
  let a := eLpNorm (frameLength (flat (le_refl 1)) (e C)) 4 volume
  let K := max 1 a.toReal
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,hK,?_,flat_density hK,e_regular C,?_,fun t x i => hasDerivAt_const _ _,?_,not_three C⟩
  · have he : (flat hK).ρ = fun _ => 1 := funext (flat_density hK)
    have hz : (fun x => WithLp.toLp 2 (fun i => fderiv ℝ (flat hK).ρ x (axis i)) : X → X) = 0 := by
      ext x i
      simp [he]
    rw [densityBound,hz,eLpNorm_zero]
    exact zero_le
  · intro x i j
    rw [e_apply,e_apply]
    exact orthonormal_iff_ite.mp (ortho C x) i j
  · have ht : a < ⊤ := (finite C).2
    have hu := ENNReal.ofReal_le_ofReal (show a.toReal ≤ K from le_max_right _ _)
    rw [ENNReal.ofReal_toReal ht.ne] at hu
    exact hu

end Curvature.Sharp.Frame.Example
