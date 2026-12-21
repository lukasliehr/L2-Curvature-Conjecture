import Curvature.Einstein.EndWaves.Transfer.Coefficients
import Curvature.Einstein.EndWaves.Transfer.Lift

/-!
# Energy before estimating the commutator

For Lemma 27.40 lift the entire left hand side into L². Its continuity
then follows from the H¹ lift of p∂ᵢU and coefficient continuity.
Both orientations use the same coefficient cost and time-block bounds.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator BoundedContinuousFunction
  RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Sobolev (axis Hs classicalGradient)
open Iteration (Domain Order size familySize)
open Iteration.Energy (H₁ L₂ Coefficients maps signed_derivative norm_sign cost)
open Reduction (State E)

def residual (p : Domain → ℝ) (g : X → Sym 4) (i : Fin 3) : Iteration.Field State :=
  fun t x => Reduction.A₀ (metricRow g t x) (weightedVelocity p g i t x) +
    ∑ j : Fin 3, Reduction.A (metricRow g t x) j (Iteration.spatial (W p g i) j t x)

def forceSize (p : Domain → ℝ) (g : X → Sym 4) := familySize Finset.univ (residual p g)

namespace Window

variable {p : Domain → ℝ} {Λ L T t σ : ℝ} {g : X → Sym 4}
    (h : Window Λ L T g) (hp : Cutoff p)
local notation "I" => Icc (-T) T
local notation "J" => Icc 0 T

include h hp

theorem weighted_mem (ht : t ∈ I) : MemLp (p • gradient g t) 2 := by
  refine memLp_piLp_iff.mpr fun i => ?_
  exact (Lp.memLp _).ae_eq (h.u_ae hp i ht)

theorem weighted_norm (ht : t ∈ I) :
    Wave.familyNorm Finset.univ (fun i => Wave.value (h.u hp i t)) = Z p g t := by
  apply (sq_eq_sq₀ (Wave.familyNorm_nonneg _ _) (show 0 ≤ Z p g t from ENNReal.toReal_nonneg)).mp
  rw [Wave.familyNorm_sq,Z,Sobolev.eLpNorm_gradient_sq (h.weighted_mem hp ht)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Lp.norm_def,eLpNorm_congr_ae (h.u_ae hp i ht)]
    rfl

theorem Z_cont : ContinuousOn (Z p g) I :=
  (Wave.familyNorm_continuous Finset.univ
    (u := fun i s => Wave.value (h.u hp i s))
    (fun i _ => Wave.value.continuous.comp_continuousOn (h.u_cont hp i))).congr
      (fun _ ht => (h.weighted_norm hp ht).symm)

variable (c : Coefficients (Filled.region h.elliptic) L T σ (metricRow g))

def forcing (i : Fin 3) (t : ℝ) : L₂ :=
  Wave.multiply (c.a t) (σ • h.v hp i (σ*t)) +
    ∑ j, Wave.multiply (c.b j t) (Wave.weakD j (h.u hp i (σ*t)))

set_option maxHeartbeats 450000 in
theorem forcing_cont (hσ : σ = -1 ∨ σ = 1)
    (ha : ContinuousOn c.a J) (hb : ∀ j, ContinuousOn (c.b j) J) (i : Fin 3) :
    ContinuousOn (h.forcing hp c i) J := by
  have hc : ContinuousOn (fun s => σ*s) J := (continuous_const.mul continuous_id).continuousOn
  exact ((Wave.multiply.continuous.comp_continuousOn ha).clm_apply
    (((h.v_cont hp i).comp hc (maps hσ)).const_smul σ)).add
      (continuousOn_finsetSum _ fun j _ => (Wave.multiply.continuous.comp_continuousOn
        (hb j)).clm_apply ((Wave.weakD j).continuous.comp_continuousOn
          ((h.u_cont hp i).comp hc (maps hσ))))

theorem forcing_ae (hσ : σ = -1 ∨ σ = 1) (ht : t ∈ J) (i : Fin 3) :
    (h.forcing hp c i t : Domain → State) =ᵐ[volume] σ • residual p g i (σ*t) := by
  let w := fun j => Wave.multiply (c.b j t) (Wave.weakD j (h.u hp i (σ*t)))
  have he (j) : (w j : Domain → State) =ᵐ[volume]
      (fun x => σ • Reduction.A (metricRow g (σ*t) x) j (Iteration.spatial (W p g i) j (σ*t) x)) := by
    filter_upwards [Wave.multiply_ae (c.b j t) (Wave.weakD j (h.u hp i (σ*t))),
      h.weak_ae hp i j (maps hσ ht)] with x hx h'
    unfold w
    rw [hx,h',c.space _ ht]
    rfl
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [Wave.multiply_ae (c.a t) (σ • h.v hp i (σ*t)),
    Lp.coeFn_smul σ (h.v hp i (σ*t)),h.v_ae hp i (maps hσ ht),Lp.coeFn_finsetSum Finset.univ w,
    (eventually_all_finset Finset.univ).mpr (fun j _ => he j)] with x hx hv hv' hsum hall
  change Wave.multiply (c.a t) (σ • h.v hp i (σ*t)) x + ((∑ j, w j) : L₂) x = _
  rw [hx,hv,Pi.smul_apply,hv',c.time _ ht,map_smul,hsum,Finset.sum_apply,
    Finset.sum_congr rfl hall,← Finset.smul_sum,← smul_add]
  rfl

theorem force_norm (hσ : σ = -1 ∨ σ = 1) (ht : t ∈ J) :
    Wave.familyNorm Finset.univ (fun i => h.forcing hp c i t) = forceSize p g (σ*t) := by
  unfold Wave.familyNorm forceSize familySize
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [Lp.norm_def,eLpNorm_congr_ae (h.forcing_ae hp c hσ ht i),eLpNorm_const_smul,
    ← ofReal_norm,Real.norm_eq_abs,Iteration.Energy.abs_sign hσ,ENNReal.ofReal_one,one_mul]

theorem signed_energy (hσ : σ = -1 ∨ σ = 1) :
    let R := Filled.region h.elliptic
    ContinuousOn (fun s => forceSize p g (σ*s)) J ∧ ∀ t ∈ J,
    Z p g (σ*t) ≤ Real.sqrt (R.timeUpper / R.timeLower) * Z p g 0 +
      R.timeLower⁻¹ * ∫ s in (0:ℝ)..t,
        cost R L * Z p g (σ*s) + forceSize p g (σ*s) := by
  intro R
  obtain ⟨c,ha,hb⟩ := h.coefficients hσ
  have hc : ContinuousOn (fun s => σ*s) J := (continuous_const.mul continuous_id).continuousOn
  have hf := h.forcing_cont hp c hσ ha hb
  refine ⟨(Wave.familyNorm_continuous Finset.univ (u := h.forcing hp c) (fun i _ => hf i)).congr
    (fun _ hs => (h.force_norm hp c hσ hs).symm),fun t ht => ?_⟩
  have hs (s) (hs : s ∈ J) (x) : IsSelfAdjoint (c.a s x) := by
    rw [c.time s hs]
    exact Reduction.A₀_symm _
  have hs' (s) (hs : s ∈ J) (j x) : IsSelfAdjoint (c.b j s x) := by
    rw [c.space s hs]
    exact (IsSelfAdjoint.all σ).smul (Reduction.A_symm _ _)
  have he (s) (hs : s ∈ J) (x) (w : State) :
      R.timeLower * ‖w‖ ^ 2 ≤ ⟪w,c.a s x w⟫ ∧ ⟪w,c.a s x w⟫ ≤ R.timeUpper * ‖w‖ ^ 2 := by
    rw [c.time s hs]
    exact Reduction.bounds (L := R) (h.values_at (maps hσ hs) x) w
  have H := Wave.energy_family_le Finset.univ (a := c.a) (a' := c.a') (b := c.b) (b' := c.b')
    (u := fun i s => h.u hp i (σ*s)) (v := fun i s => σ • h.v hp i (σ*s))
    (g := h.forcing hp c) h.time R.timeLower_pos c.cont c.dt hs hs' c.dx he c.bound
    (fun i _ => (h.u_cont hp i).comp hc (maps hσ))
    (fun i _ => ((h.v_cont hp i).comp hc (maps hσ)).const_smul σ)
    (fun i _ => hf i) (fun i _ _ hs => signed_derivative hσ (h.u_deriv hp i (maps hσ hs)))
    (fun _ _ _ _ => rfl) ht
  rw [h.weighted_norm hp (maps hσ ht),mul_zero,h.weighted_norm hp
    (show (0:ℝ) ∈ I from ⟨neg_nonpos.mpr h.time.le,h.time.le⟩)] at H
  refine H.trans_eq (congrArg (_ + ·) (congrArg (_ * ·) (intervalIntegral.integral_congr ?_)))
  intro s hs
  have hm := uIcc_subset_Icc (left_mem_Icc.mpr h.time.le) ht hs
  dsimp only
  rw [h.weighted_norm hp (maps hσ hm),h.force_norm hp c hσ hm]

end Window
end Curvature.Einstein.EndWaves.Transfer
