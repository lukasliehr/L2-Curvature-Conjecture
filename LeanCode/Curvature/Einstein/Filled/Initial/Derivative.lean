import Curvature.Einstein.Filled.Initial.Rows

/-!
# Weighted derivative of the canonical state

For Lemma 27.54 the compact range controls both the gauge coefficient
and its first derivative. The already assembled raw array may be used
in both slots of the quadratic product.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Filled

open Sobolev (axis S₃ classicalGradient)
open Weighted (weight)
open Iteration (Domain size)
open CanonicalSlab (initial initialMetric)
open CanonicalSlab.State (rawFactor rawFactor_nonneg correction correction_smooth)
open EndWaves.Transfer (Bound)
open EndWaves.Slab (raw)
open Reduction (State)

variable {Λ C : ℝ} {h k : ConstraintFields.Field}

structure GaugeBound (Λ C : ℝ) : Prop where
  positive : 0 < C
  bound : ∀ z, Reduction.decode z ∈ K Λ → ‖correction z‖ ≤ C
  derivative : ∀ z, Reduction.decode z ∈ K Λ → ‖fderiv ℝ correction z‖ ≤ C

theorem gauge_bound (hΛ : 1 ≤ Λ) : ∃ C : ℝ, GaugeBound Λ C := by
  let R := region hΛ
  obtain ⟨B,hB⟩ := (Reduction.region_compact R).exists_bound_of_continuousOn
    (f := correction) (correction_smooth.continuousOn.mono (Reduction.region_subset R))
  refine ⟨max (max 1 B) (Iteration.Energy.differentialBound R correction),?_,
    fun z hz => (hB z hz).trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun z hz => (Iteration.Energy.differential_le R correction_smooth hz).trans (le_max_right _ _)⟩
  exact zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))

namespace Datum

variable (d : Datum Λ h k)
include d

theorem value (hΛ : 1 ≤ Λ) (x : Domain) :
    Reduction.decode (initialMetric h x) ∈ K Λ := by
  rw [show Reduction.decode (initialMetric h x) = CanonicalData.g₀ h x from
    congrFun (CanonicalSlab.pull_initial h k).1 x]
  exact C_subset_K hΛ (CanonicalSlab.data_values d.patch d.bounds x)

theorem first_bound (hΛ : 1 ≤ Λ) (hc : GaugeBound Λ C) (i : Fin 3) (x : Domain) :
    ‖(weight • classicalGradient (initial h k)) x i‖ ≤ C *
      (‖(weight • classicalGradient (raw h k)) x‖ +
        ‖(weight • raw h k) x‖ * ‖raw h k x‖) := by
  let z := initialMetric h x
  let U := raw h k x
  let q := fderiv ℝ (initialMetric h) x (axis i)
  let Y := classicalGradient (raw h k) x
  have hz : Reduction.decode z ∈ K Λ := d.value hΛ x
  have hq : ‖q‖ ≤ ‖U‖ := by
    have hr := Reduction.row_le i.succ (raw h k x)
    rw [EndWaves.Slab.raw,Iteration.initialState_space] at hr
    exact hr
  have ha := ((correction_smooth.contDiffAt (Reduction.domain_open.mem_nhds
    ((region hΛ).subset hz))).differentiableAt (by simp)).hasFDerivAt
  have hb := ((EndWaves.Slab.initial_smooth d.patch).differentiable (by simp) x).hasFDerivAt
  have hr := ((EndWaves.Slab.raw_smooth d.patch).differentiable (by simp) x).hasFDerivAt
  have he : classicalGradient (initial h k) x i =
      correction z (Y i) + fderiv ℝ correction z q U := by
    rw [CanonicalSlab.State.corrected h k d.patch]
    exact DFunLike.congr_fun ((ha.comp x hb).clm_apply hr).fderiv (axis i)
  have hy : ‖correction z (Y i)‖ ≤ C * ‖Y‖ :=
    ((correction z).le_of_opNorm_le (hc.bound _ hz) _).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) hc.positive.le)
  have hh : ‖fderiv ℝ correction z q U‖ ≤ C * ‖U‖ * ‖U‖ :=
    (fderiv ℝ correction z q).le_of_opNorm_le
      (((fderiv ℝ correction z).le_of_opNorm_le (hc.derivative _ hz) q).trans
        (mul_le_mul_of_nonneg_left hq hc.positive.le)) _
  change ‖weight x • classicalGradient (initial h k) x i‖ ≤
    C * (‖weight x • Y‖ + ‖weight x • U‖ * ‖U‖)
  rw [he,norm_smul,norm_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add hy hh)) (norm_nonneg _)).trans_eq (by ring)

def derivativeFactor (C : ℝ) := 3 * (C *
  (12 * rowCost + S₃ * (12 * rowCost + rawFactor 2) *
    (Weighted.euclideanConstant.toReal * rawFactor 2)))

omit d in
theorem derivativeFactor_nonneg (hc : 0 ≤ C) : 0 ≤ derivativeFactor C := by
  have := rowCost_pos
  have := Sobolev.S₃_pos
  have := rawFactor_nonneg 2
  unfold derivativeFactor
  positivity

theorem weighted_initial (hΛ : 1 ≤ Λ) (hc : GaugeBound Λ C) :
    Bound 2 (weight • classicalGradient (initial h k))
      (derivativeFactor C * (1 + N h k)^2 * N h k) := by
  haveI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have h₁ := (d.raw_six.norm.mul d.raw_three.norm 2)
  have h₂ := (d.weighted_raw.norm.add h₁ (by norm_num)).scale hc.positive.le
  have hs : Continuous (weight • classicalGradient (initial h k)) :=
    Weighted.weight_smooth.continuous.smul
      (Sobolev.classicalGradient_continuous ((EndWaves.Slab.state_smooth d.patch).of_le (by simp)))
  have hb (i : Fin 3) := h₂.dominate (g := fun x => (weight • classicalGradient (initial h k)) x i)
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => State) i).continuous.comp hs).aestronglyMeasurable
    (fun x => (d.first_bound hΛ hc i x).trans (Real.le_norm_self _))
  refine (Bound.gradient (G := weight • classicalGradient (initial h k)) hb (by norm_num)).mono ?_
  let n := N h k
  let A := 3 * (C * (12 * rowCost))
  let B := 3 * (C * (S₃ * (12 * rowCost + rawFactor 2) *
    (Weighted.euclideanConstant.toReal * rawFactor 2)))
  have hn := N_nonneg h k
  have hC := hc.positive
  have hw := rowCost_pos
  have hS := Sobolev.S₃_pos
  have hr := rawFactor_nonneg 2
  have ha : 0 ≤ A := by unfold A; positivity
  have hb' : 0 ≤ B := by unfold B; positivity
  have hsmall : N h k ≤ (1+N h k)^2 * N h k :=
    le_mul_of_one_le_left hn (one_le_pow₀ (by linarith))
  have hlarge : N h k ^ 2 ≤ (1+N h k)^2 * N h k := by
    rw [sq (N h k)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hn
  calc
    _ = A * n + B * n^2 := by unfold A B n; ring
    _ ≤ A * ((1+n)^2*n) + B * ((1+n)^2*n) := add_le_add
      (mul_le_mul_of_nonneg_left hsmall ha) (mul_le_mul_of_nonneg_left hlarge hb')
    _ = _ := by unfold derivativeFactor A B n; ring

end Datum
end Curvature.Einstein.Filled
