import Curvature.Weighted.Euclidean.Regular

/-!
# Bounded radial multipliers for the weighted estimate

The harmonic mean cutoff has derivative of norm at most one for
every positive parameter. The last lemma puts the square multiplier
times each first derivative into the homogeneous test space.

See `sc:weighted-elliptic:euclidean`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Euclidean

open Sobolev Sobolev.Homogeneous Elliptic.QuotientEnergy


def truncate (N : ℝ) (x : X) := ((weight x)⁻¹ + N⁻¹)⁻¹

variable {N : ℝ}

theorem truncate_bounds (hN : 0 < N) (x : X) :
    0 < truncate N x ∧ truncate N x ≤ weight x ∧ truncate N x ≤ N := by
  have hw := weight_pos x
  have hp : 0 < (weight x)⁻¹ + N⁻¹ := by positivity
  exact ⟨inv_pos.mpr hp,(inv_le_comm₀ hp hw).mpr (le_add_of_nonneg_right (by positivity)),
    (inv_le_comm₀ hp hN).mpr (le_add_of_nonneg_left (by positivity))⟩

theorem truncate_smooth (hN : 0 < N) : ContDiff ℝ ∞ (truncate N) := by
  refine ((weight_smooth.inv (fun x => (weight_pos x).ne')).add contDiff_const).inv ?_
  intro x
  have hw := weight_pos x
  change (weight x)⁻¹ + N⁻¹ ≠ 0
  positivity

theorem truncate_derivative (hN : 0 < N) (x v : X) :
    fderiv ℝ (truncate N) x v =
      (truncate N x / weight x) ^ 2 * (⟪x,v⟫ / weight x) := by
  have hw := weight_pos x
  have hd := (hasDerivAt_inv hw.ne').comp_hasFDerivAt x
    (weight_smooth.differentiable (by simp) x).hasFDerivAt
  have hd' := (hasDerivAt_inv (show (weight x)⁻¹ + N⁻¹ ≠ 0 by positivity)).comp_hasFDerivAt x
    (hd.add_const N⁻¹)
  refine (DFunLike.congr_fun hd'.fderiv v).trans ?_
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,weight_derivative]
  unfold truncate
  simp only [div_pow,inv_pow]
  ring

theorem truncate_gradient (hN : 0 < N) (x : X) : ‖classicalGradient (truncate N) x‖ ≤ 1 := by
  let c := (truncate N x / weight x) ^ 2
  have hs : c ≤ 1 := pow_le_one₀ (div_nonneg (truncate_bounds hN x).1.le (weight_pos x).le)
    ((div_le_one (weight_pos x)).mpr (truncate_bounds hN x).2.1)
  have he : classicalGradient (truncate N) x = c • ((weight x)⁻¹ • x) := by
    ext i
    change fderiv ℝ (truncate N) x (axis i) = _
    rw [truncate_derivative hN]
    simp [axis,EuclideanSpace.inner_single_right,c,div_eq_mul_inv,mul_comm]
  rw [he,norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos x).le)]
  exact mul_le_one₀ hs (mul_nonneg (inv_nonneg.mpr (weight_pos x).le) (norm_nonneg x))
    ((inv_mul_le_iff₀ (weight_pos x)).mpr (by rw [mul_one]; exact norm_le_weight x))

theorem truncate_limit (x : X) :
    Tendsto (fun n : ℕ => truncate (n+1) x) atTop (𝓝 (weight x)) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have he := (tendsto_const_nhds (x := (weight x)⁻¹)).add ht
  rw [add_zero] at he
  simpa only [truncate,inv_inv] using (he.inv₀ (inv_ne_zero (weight_pos x).ne'))

theorem truncate_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : X → E}
    (hN : 0 < N) (hG : MemLp G 2 volume) : MemLp (truncate N • G) 2 volume := by
  refine hG.of_le_mul (c := N) ((truncate_smooth hN).continuous.aestronglyMeasurable.smul hG.1)
    (.of_forall fun x => ?_)
  change ‖truncate N x • G x‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (truncate_bounds hN x).1.le]
  exact mul_le_mul_of_nonneg_right (truncate_bounds hN x).2.2 (norm_nonneg _)

def testRow (m : ℝ) (d G : X) (H : Hess) (i : Fin 3) : X :=
  m ^ 2 • H i + (2 * m * G i) • d

variable {u : Energy} {f : X → ℝ} {H : X → Hess}

theorem Regular.test (h : Regular u f H) (hN : 0 < N) (i : Fin 3) :
    ∃ v : Energy, ⇑v.gradient =ᵐ[volume] fun x =>
      testRow (truncate N x) (classicalGradient (truncate N) x) (u.gradient x) (H x) i := by
  let m := truncate N
  let d := classicalGradient m
  let g := fun x => u.gradient x i
  let R := fun x => H x i
  let T := fun x => testRow (m x) (d x) (u.gradient x) (H x) i
  have hs : ContDiff ℝ ∞ m := truncate_smooth hN
  have hg : MemLp g 2 volume := (Lp.memLp u.gradient).eval_piLp i
  have hR : MemLp R 2 volume := h.mem.eval_piLp i
  have hm : MemLp (fun x => m x ^ 2 • g x) 2 volume := by
    have he : (fun x => m x ^ 2 • g x) = m • m • g := funext fun x => by
      change _ = m x • m x • g x
      rw [smul_smul,sq]
    rw [he]
    exact truncate_mem hN (truncate_mem hN hg)
  have hT : MemLp T 2 volume := by
    have h₁ : MemLp (fun x => m x ^ 2 • R x) 2 volume := by
      have he : (fun x => m x ^ 2 • R x) = m • m • R := funext fun x => by
        change _ = m x • m x • R x
        rw [smul_smul,sq]
      rw [he]
      exact truncate_mem hN (truncate_mem hN hR)
    have h₂ : MemLp (fun x => (2 * m x * g x) • d x) 2 volume := by
      have hc : Continuous d := classicalGradient_continuous (hs.of_le (by simp))
      refine hg.of_le_mul (c := 2*N)
        (((continuous_const.mul hs.continuous).aestronglyMeasurable.mul hg.1).smul
          hc.aestronglyMeasurable) (.of_forall fun x => ?_)
      rw [norm_smul,norm_mul,Real.norm_of_nonneg (mul_nonneg (by norm_num)
        (truncate_bounds hN x).1.le)]
      exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (truncate_bounds hN x).1.le) (norm_nonneg (g x))) (truncate_gradient hN x)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (truncate_bounds hN x).2.2 (by norm_num)) (norm_nonneg _))
    exact h₁.add h₂
  have hd : HasWeakGradient ⊤ (fun x => m x ^ 2 • g x) T := by
    have he (x : X) (j : Fin 3) :
        fderiv ℝ (fun y => m y ^ 2) x (axis j) = 2 * m x * d x j := by
      rw [((hs.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv]
      norm_num [smul_apply,d,classicalGradient]
    have hw := (h.commute i).mul_cutoff (hs.pow 2).contDiffOn
    refine ⟨hw.1,fun j => (hw.2 j).congr EventuallyEq.rfl (.of_forall fun x => ?_)⟩
    change m x ^ 2 * H x i j + fderiv ℝ (fun y => m y ^ 2) x (axis j) * g x =
      m x ^ 2 * H x i j + (2 * m x * g x) * d x j
    rw [he]
    ring
  obtain ⟨v,_,hv⟩ := (h1_l6 ℝ (G := T) hm hd.2 (fun j => hT.eval_piLp j)).2.2
  exact ⟨v,hv⟩

end Curvature.Weighted.Euclidean
