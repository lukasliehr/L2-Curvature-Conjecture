import Curvature.Initial.ForcedStrip.LapseMultipliers.Derivative
import Curvature.Initial.ForcedStrip.LapseMultipliers.Action

/-!
# Reciprocal powers of the lapse

For `st:initial-angular:lapse-multipliers`, the chain rule on the
closed strip gives the derivative of each coefficient. The scalar
slot of the complex array uses the absolute value and its real
gradient has exactly the tangential length.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.LapseMultipliers
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times length)
open Norms (leafLp)
open Low (vectorSize)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field}
    (h : Datum T CL ε g k F) (w : Sphere)
    {s : ℝ} {x : Ambient} {j : ℕ}

def reciprocal (F : Phase) (g : Field) (w : Sphere) (j : ℕ) (x : Ambient) :=
  (F.a g w x)⁻¹ ^ j

include h

theorem regular (j : ℕ) : Regular (F.S w) (reciprocal F g w j) := by
  intro x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := (h.inverse.joint_a h.ambient).restrict w x hx
  let V := O ∩ {y | 0 < v y}
  have hV : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    have ht := (hv.continuousOn.continuousAt (ho.mem_nhds hy.1)).eventually
      (lt_mem_nhds (show 0 < v y from hy.2))
    exact inter_mem (ho.mem_nhds hy.1) ht
  have ha (y) (hy : y ∈ V) : 0 < v y := hy.2
  refine ⟨V,fun y => (v y)⁻¹ ^ j,hV,⟨hxO,?_⟩,
    ((hv.mono (show V ⊆ O from inter_subset_left)).inv (fun y hy => (ha y hy).ne')).pow j,?_⟩
  · change 0 < v x
    rw [he ⟨hxO,hx⟩]
    exact h.inverse.a_pos h.ambient.data.positive w hx
  · intro y hy
    simp only [reciprocal,he ⟨hy.1.1,hy.2⟩]

theorem reciprocal_derivative (hj : 1 ≤ j) (hx : x ∈ F.S w) :
    F.dP g w (reciprocal F g w j) x =
      (-(j:ℝ) * (F.a g w x)⁻¹ ^ (j+1)) • F.dP g w (F.a g w) x := by
  let a := F.a g w
  have ha : 0 < a x := h.inverse.a_pos h.ambient.data.positive w hx
  have hd : HasFDerivWithinAt a (fderivWithin ℝ a (F.S w) x) (F.S w) x :=
    (((h.inverse.joint_a h.ambient).restrict w).smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have he : fderivWithin ℝ (reciprocal F g w j) (F.S w) x =
      (-(j:ℝ) * (a x)⁻¹ ^ (j+1)) • fderivWithin ℝ a (F.S w) x := by
    refine (((hasDerivAt_inv ha.ne').comp_hasFDerivWithinAt x hd).pow j).fderivWithin
        (F.unique w x hx) |>.trans ?_
    rw [smul_smul,nsmul_eq_mul,Function.comp_apply,← inv_pow]
    rw [show j+1 = j-1+2 by omega,pow_add]
    ring_nf
  change F.projectionCLM g w x ((RicciCoordinates.form (g x)).inverse
    (fderivWithin ℝ (reciprocal F g w j) (F.S w) x)) = _
  rw [he,map_smul,map_smul]
  rfl

theorem inv_bound (hsmall : CL*ε ≤ 1/2) (hx : x ∈ F.S w) :
    0 < (F.a g w x)⁻¹ ∧ (F.a g w x)⁻¹ ≤ 2 := by
  have ha := h.inverse.a_pos h.ambient.data.positive w hx
  exact ⟨inv_pos.mpr ha,(inv_le_iff_one_le_mul₀ ha).mpr
    (by linarith [Volume.half h w hsmall x hx])⟩

theorem reciprocal_bound (hsmall : CL*ε ≤ 1/2) (hj : j ∈ Icc 1 3) (hx : x ∈ F.S w) :
    |reciprocal F g w j x| ≤ 8 ∧
    length (g x) (F.dP g w (reciprocal F g w j) x) ≤
      48 * length (g x) (F.dP g w (F.a g w) x) := by
  obtain ⟨ha,hb⟩ := inv_bound h w hsmall hx
  have he {m n : ℕ} (hm : m ≤ n) : (F.a g w x)⁻¹ ^ m ≤ (2:ℝ)^n :=
    (pow_le_pow_left₀ ha.le hb m).trans (pow_le_pow_right₀ (by norm_num) hm)
  constructor
  · rw [reciprocal,abs_of_nonneg (pow_nonneg ha.le _)]
    exact (he hj.2).trans (by norm_num)
  rw [reciprocal_derivative h w hj.1 hx,length_smul (h.ambient.data.positive x),
    abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (pow_nonneg ha.le _)]
  have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast hj.2
  exact mul_le_mul_of_nonneg_right ((mul_le_mul hj' (he (Nat.succ_le_succ hj.2))
    (pow_nonneg ha.le _) (by norm_num)).trans (by norm_num)) (Real.sqrt_nonneg _)

theorem scalar_coefficient (hs : s ∈ times 2) {f : Ambient → ℝ} (hf : Regular (F.S w) f) :
    Leaf.coefficient g F w s (coefficientField f) =
      leafLp F g w s ⊤ (fun x => |f x|) + leafLp F g w s 2 (vectorSize g (F.dP g w f)) := by
  have hz : Regular (F.S w) (fun _ => (0:ℝ)) :=
    fun _ _ => ⟨univ,fun _ => 0,isOpen_univ,trivial,contDiffOn_const,fun _ _ => rfl⟩
  change Leaf.lpRow F g w s ⊤ (Leaf.ofReal (Norms.components (scalar ∘ f))) +
    leafLp F g w s 2 (fun x => Leaf.combined (F.tensorPLength g w (scalar ∘ f) x)
      (F.tensorPLength g w (scalar ∘ (fun _ => (0:ℝ))) x)) = _
  rw [Leaf.lpRow_ofReal,show Norms.magnitude g (scalar ∘ f) = fun x => |f x| from
    funext fun _ => scalar_length _ _]
  refine congrArg (_ + ·) (eLpNorm_congr_ae (.of_forall fun y => ?_))
  have hx := F.mem w (z := (s,y)) ⟨hs,trivial⟩
  simp only [Phase.pullScalar,scalar_tangent h hf hx,Leaf.combined]
  simp only [Phase.tensorPLength,
    scalar_deriv hz hx,scalar_length,fderivWithin_const_apply,zero_apply,
    abs_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,Real.sqrt_zero,add_zero]
  exact Real.sqrt_sq (Real.sqrt_nonneg _)

end Curvature.Initial.ForcedStrip.LapseMultipliers
