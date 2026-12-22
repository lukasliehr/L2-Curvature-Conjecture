import Curvature.Initial.SmoothProfile.Spatial

/-!
# The angular differential in the full Cartesian H¹ norm

Apply the classical chain rule in each round slot, then take
the Euclidean square sum in both indices. Uniqueness of the weak
gradient identifies this calculation with the Fourier norm.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open scoped ENNReal
open Sobolev (classicalGradient HasWeakGradient Hs axis)
open DiagonalCaps (H1real)

def supportCost := (volume (closedBall (0:Space) (3/2)) ^ (1/2:ℝ)).toReal
def mixedDerivativeCost (C K : ℝ) :=
  (3*2)*(K*(PacketSobolev.cost C + PacketSobolev.cost C) + (3*K)*stateCost C)
def mixedCost (C K : ℝ) := angularCost C K * supportCost + mixedDerivativeCost C K

theorem h1_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Space → E}
    (hs : ContDiff ℝ (∞:ℕ∞ω) f) (hc : HasCompactSupport f) :
    H1real f ≤ eLpNorm f 2 volume + eLpNorm (classicalGradient f) 2 volume := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨u,hu⟩ := PacketSobolev.one hs hc
  obtain ⟨g,hg⟩ := Hs.real_exists_gradient u
  have hh : HasWeakGradient ⊤ f (classicalGradient f) :=
    ⟨hs.continuous.locallyIntegrable.locallyIntegrableOn _,fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn (hs.of_le (by simp)).contDiffOn _⟩
  have hi : HasWeakGradient ⊤ f g :=
    ⟨hh.1,fun j => (hg.2 j).congr (ae_restrict_of_ae hu) .rfl⟩
  have he : ⇑g =ᵐ[volume] classicalGradient f := by simpa using hi.unique hh
  rw [PacketSobolev.h1_eq u hu,← eLpNorm_congr_ae hu,← eLpNorm_congr_ae he,
    ← Lp.enorm_def,← Lp.enorm_def,← ofReal_norm,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ (by positivity)
  rw [Hs.real_norm_one_sq hg]
  nlinarith [mul_nonneg (norm_nonneg (Hs.realPhysical zero_le_one u)) (norm_nonneg g)]

theorem supported_bound {E : Type*} [NormedAddCommGroup E] {f : Space → E}
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C) (he : ∀ x, 3/2 ≤ ‖x‖ → f x = 0) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (C * supportCost) := by
  let B := closedBall (0:Space) (3/2)
  refine le_trans (b := eLpNorm (B.indicator fun _ => C) 2 volume) (eLpNorm_mono fun x => ?_) ?_
  · by_cases hx : x ∈ B
    · rw [indicator_of_mem hx,Real.norm_of_nonneg hc]
      exact hf x
    rw [he x (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))).le,norm_zero]
    exact norm_nonneg _
  rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by norm_num),
    ← ofReal_norm,Real.norm_of_nonneg hc,ENNReal.toReal_ofNat,ENNReal.ofReal_mul hc,supportCost,
    ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg
      (by norm_num : (0:ℝ) ≤ 1/2) measure_closedBall_lt_top.ne).ne]

variable {P : Parameters} {ε K : ℝ} (D : Input P ε) (w : Sphere)
    {W : Word} (h : Control W.value State.B K)
include h

theorem mixed_pointwise (x : Space) :
    ‖classicalGradient (dr D W w) x‖ ≤ (3*2) *
      (K * (‖fderiv ℝ (D.angularLapse w) x‖ + ‖fderiv ℝ (D.angularError w) x‖) +
       (3*K) * ‖fderiv ℝ (Z D w) x‖) := by
  have hp := h.pos
  refine (classical_bound ..).trans ?_
  rw [mul_assoc (3:ℝ) 2]
  refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_)
    (by norm_num)
  intro v
  rw [mul_assoc (2:ℝ),← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  refine two_slots (fun i => ?_)
  have he : fderiv ℝ (fun y => dr D W w y i) x v = (fderiv ℝ (dr D W w) x v) i :=
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      ((dr_smooth D W w).differentiable (by simp) x).hasFDerivAt).fderiv) v
  rw [← he]
  exact ((fderiv ℝ (fun y => dr D W w y i) x).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right (h.mixed_slot D w x i) (norm_nonneg _)).trans_eq (by ring))

theorem mixed_derivative :
    eLpNorm (classicalGradient (dr D W w)) 2 volume ≤ ENNReal.ofReal (mixedDerivativeCost P.C K * ε) := by
  have ht := inputs D w
  have hl := estimate_derivative D (angular_lapse_smooth D w) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    id measurable_id ht.angular_lapse
  have hn := estimate_derivative D (angular_error_smooth D w) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    id measurable_id ht.angular_normal
  exact ((((hl.add hn).scale h.pos.le).add
    ((state_two D w).scale (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h.pos.le))).scale
      (by norm_num : (0:ℝ) ≤ 3*2)).dominate (mixed_pointwise D w h)

theorem mixed_bound : H1real (dr D W w) ≤ ENNReal.ofReal (mixedCost P.C K * ε) := by
  have hk := h.pos
  have hc := P.pos
  have hε := D.size.1
  have hm := PacketSobolev.cost_pos P.one
  have hn := stateCost_pos P.one
  have ha : 0 ≤ angularCost P.C K := by unfold angularCost lowCost; positivity
  have hs : 0 ≤ supportCost := ENNReal.toReal_nonneg
  have hd : 0 ≤ mixedDerivativeCost P.C K := by unfold mixedDerivativeCost; positivity
  refine (h1_bound (dr_smooth D W w) (PacketSobolev.supported (dr_off D W w))).trans ?_
  refine (add_le_add (supported_bound (mul_nonneg ha hε.le) (fun x => h.angular D w x)
    (dr_off D W w)) (mixed_derivative D w h)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold mixedCost
  ring

end Curvature.Initial.SmoothProfile
