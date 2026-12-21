import Curvature.WaveAtlas.Compare.Coordinates

/-!
# Comparing spatial metrics along fixed product labels

For `st:fd203-3:compare` use the logarithm of the squared
length of each nonzero spatial vector. A single bound on the
closed interval from zero to t treats both signs of t.
-/

open Filter Module Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Real Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.Compare
open Sobolev (axis)
open Weighted (X)
open Einstein (metric point spacePart Sym)
open Einstein.CanonicalData (sliceIn spatialOut)
open NormalFoliation (Block space time)
open Forms (K₂ C₂)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L J : ℝ} {U : Set (ℝ × E)} {n : ℝ × E → ℝ} {H : ℝ × E → Chart.Form E}
    {g : ℝ × E → Chart.Form (ℝ × E)} {z : ℝ × E}

variable (B : Block U n H g)
include B

omit [FiniteDimensional ℝ E] in
theorem metric_derivative {s : ℝ} {x : E} (hs : (s,x) ∈ U) (v : E) :
    HasDerivAt (fun r => H (r,x) v v)
      (-2*n (s,x)*NormalFoliation.k n g (s,x) v v) s := by
  rw [← B.metric_evolution hs]
  have h := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval (B.dh hs).hasFDerivAt v) v
  have hc := h.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  exact hc

theorem along {t : ℝ} {x : E} (hs : ∀ s ∈ uIcc 0 t, (s,x) ∈ U)
    (hw : ∀ s ∈ uIcc 0 t, Nonempty (Coordinates L J g (s,x))) (v : E) :
    Real.exp (-(C₂ L J * |t|)) * H (0,x) v v ≤ H (t,x) v v ∧
      H (t,x) v v ≤ Real.exp (C₂ L J * |t|) * H (0,x) v v := by
  by_cases hv : v = 0
  · simp [hv]
  let q := fun r => H (r,x) v v
  let d := fun r => -2*n (r,x)*NormalFoliation.k n g (r,x) v v / q r
  have hq (s) (h : s ∈ uIcc 0 t) : 0 < q s := B.spacelike _ (hs s h) v hv
  have hd (s) (h : s ∈ uIcc 0 t) :
      HasDerivWithinAt (fun r => Real.log (q r)) (d s) (uIcc 0 t) s :=
    ((metric_derivative B (hs _ h) v).log (hq s h).ne').hasDerivWithinAt
  have hb (s) (h : s ∈ uIcc 0 t) : ‖d s‖ ≤ C₂ L J := by
    obtain ⟨A⟩ := hw _ h
    have ht := A.lapse_bounds B (hs _ h)
    have hh := A.quadratic B (hs _ h) v
    unfold d
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (hq s h),div_le_iff₀ (hq s h),abs_mul,
      abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (B.positive _ (hs _ h)),
      C₂,mul_assoc (2*L)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) hh
      (abs_nonneg _) (mul_nonneg (by norm_num) A.wave.positive.le)
  have he := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_le] at he
  have h₀ := hq 0 left_mem_uIcc
  have ht := hq t right_mem_uIcc
  constructor
  · have H' := Real.exp_le_exp.mpr (le_sub_iff_add_le.mp he.1)
    rw [Real.exp_add,Real.exp_log h₀,Real.exp_log ht] at H'
    exact H'
  · have H' := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp he.2)
    rw [Real.exp_add,Real.exp_log h₀,Real.exp_log ht] at H'
    exact H'

end Curvature.WaveAtlas.Compare
