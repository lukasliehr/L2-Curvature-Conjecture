import Curvature.Initial.ForcedStrip.LapseMultipliers.Split

/-!
# Differentiating the projected lapse gradient

For `st:initial-angular:lapse-multipliers`, differentiate the product
of q with the normal using the closed-strip differential. The normal
component of the derivative of the projected gradient is counted
directly, without replacing it by a second derivative of the lapse.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.LapseMultipliers
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open Low (vectorSize)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (h : Datum T CL ε g k F) {x : Ambient}

private theorem sub_le {G : Mat 3} (hp : G.PosDef) (u v : Ambient) :
    length G (u-v) ≤ length G u + length G v := by
  simp only [← vector_length hp,map_sub,Norms.length]
  refine Eq.trans_le (congrArg (‖·‖) ?_) (norm_sub_le _ _)
  ext i
  simp [Norms.change_apply,mul_sub,Finset.sum_sub_distrib]

theorem length_smul {G : Mat 3} (hp : G.PosDef) (a : ℝ) (u : Ambient) :
    length G (a • u) = |a| * length G u := by
  apply (sq_eq_sq₀ (show 0 ≤ length G (a • u) from Real.sqrt_nonneg _)
    (show 0 ≤ |a| * length G u from mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [length_sq hp,mul_pow,length_sq hp,sq_abs,map_smul,map_smul,smul_apply]
  simp only [smul_eq_mul]
  ring

include h

theorem derivative (hx : x ∈ F.S w) (u : Ambient) :
    F.vectorD g w (F.dP g w (F.a g w)) x u =
    F.vectorD g w (F.gradScalar g w (F.a g w)) x u -
      fderivWithin ℝ (F.q g w) (F.S w) x u • F.N g w x -
      F.q g w x • F.vectorD g w (F.N g w) x u := by
  have he : F.dP g w (F.a g w) = fun z =>
      F.gradScalar g w (F.a g w) z - F.q g w z • F.N g w z := by
    funext z
    rw [Phase.dP,Phase.projection,form_symm (h.ambient.data.metric_symm z)]
    rfl
  have hq := ((h.inverse.joint_q h.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  have hn := ((h.inverse.joint_N h.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  have hg := ((h.inverse.joint_grad_a h.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  have hu := F.unique w x hx
  have hqn : DifferentiableWithinAt ℝ (fun z => F.q g w z • F.N g w z) (F.S w) x :=
    hq.smul hn
  rw [he]
  simp only [Phase.vectorD,fderivWithin_fun_sub hu hg hqn,
    fderivWithin_fun_smul hu hq hn,sub_apply,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,map_smul,map_sub,smul_add]
  abel

theorem pointwise (hx : x ∈ F.S w) :
    F.vectorDLength g w (F.dP g w (F.a g w)) x ≤
      2 * (F.vectorPLength g w (F.gradScalar g w (F.a g w)) x +
        vectorSize g (F.dP g w (F.q g w)) x +
        |F.q g w x| * F.vectorDLength g w (F.N g w) x) +
        vectorSize g (F.vectorN g w (F.dP g w (F.a g w))) x := by
  let e := F.leafFrame g w x
  let p := F.dP g w (F.a g w)
  let A := F.gradScalar g w (F.a g w)
  let N := F.N g w
  let q := F.q g w
  let B := F.vectorPLength g w A x + vectorSize g (F.dP g w q) x +
    |q x| * F.vectorDLength g w N x
  have hp := h.ambient.data.positive
  have hn : length (g x) (F.N g w x) = 1 := by rw [length,h.inverse.unit hp w hx,Real.sqrt_one]
  have hb (V : Ambient → Ambient) (i : Fin 2) :
      length (g x) (F.vectorD g w V x (e i)) ≤ F.vectorPLength g w V x :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j =>
      length (g x) (F.vectorD g w V x (e j)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hd : F.vectorPLength g w N x ≤ F.vectorDLength g w N x :=
    le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (derivative_sq h hx N).symm)
      (Real.sqrt_nonneg _)
  have hc (i : Fin 2) : |fderivWithin ℝ q (F.S w) x (e i)| ≤ vectorSize g (F.dP g w q) x := by
    apply le_of_sq_le_sq _ (show 0 ≤ vectorSize g (F.dP g w q) x from Real.sqrt_nonneg _)
    rw [sq_abs,vectorSize,← tangential_sq h hx q]
    exact Finset.single_le_sum (f := fun j => (fderivWithin ℝ q (F.S w) x (e j))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have ht (i : Fin 2) : length (g x) (F.vectorD g w p x (e i)) ≤ B := by
    unfold p; rw [derivative h hx]
    refine (sub_le (hp x) _ _).trans (add_le_add ((sub_le (hp x) _ _).trans ?_) ?_)
    · rw [length_smul (hp x),hn,mul_one]
      exact add_le_add (hb A i) (hc i)
    · rw [length_smul (hp x)]
      exact mul_le_mul_of_nonneg_left ((hb N i).trans hd) (abs_nonneg _)
  have h0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (ht 0)
  have hv : F.vectorPLength g w p x ≤ 2 * B := by
    rw [Phase.vectorPLength,Real.sqrt_le_iff]
    refine ⟨by positivity,le_trans (Finset.sum_le_sum (g := fun _ => B^2)
      fun i _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) (ht i) 2) ?_⟩
    simp
    nlinarith [sq_nonneg B]
  let R := length (g x) (F.vectorN g w p x)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  change F.vectorDLength g w p x ≤ 2 * B + R
  apply le_of_sq_le_sq _ (by positivity)
  rw [derivative_sq h hx]
  change F.vectorPLength g w p x ^ 2 + R^2 ≤ _
  nlinarith [pow_le_pow_left₀ (show 0 ≤ F.vectorPLength g w p x from Real.sqrt_nonneg _) hv 2]

end Curvature.Initial.ForcedStrip.LapseMultipliers
