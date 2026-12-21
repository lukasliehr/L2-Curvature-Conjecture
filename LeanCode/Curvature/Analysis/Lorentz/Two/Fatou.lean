import Curvature.Analysis.Lorentz.Two.Distribution
import Mathlib.Order.Filter.ENNReal
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Fatou's inequality in L^{p,2}

For st:cz-a:lorentz-two a strict superlevel of the limit lies
almost everywhere in the union of eventual superlevels. This
argument applies to outer measures, so no regularity of the
representatives is needed beyond the indicated convergence.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Lorentz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {E : Type*} [NNNorm E] {f : X → E} {F : ℕ → X → E} {p : ℝ}

theorem distribution_liminf (h : ∀ᵐ x ∂μ, Tendsto (fun n => (‖F n x‖₊ : ℝ)) atTop
    (𝓝 (‖f x‖₊ : ℝ))) (a : ℝ) :
    distribution μ f a ≤ liminf (fun n => distribution μ (F n) a) atTop := by
  let T (n : ℕ) := {x | a < (‖F n x‖₊ : ℝ)}
  let U (n : ℕ) := ⋂ m ≥ n, T m
  have hm : Monotone U := fun _ _ hnm => iInter₂_mono' fun k hk =>
    ⟨k,hnm.trans hk,Subset.rfl⟩
  have hs : {x | a < (‖f x‖₊ : ℝ)} ≤ᵐ[μ] ⋃ n, U n := by
    filter_upwards [h] with x hx
    intro hy
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hx.eventually (lt_mem_nhds hy))
    exact mem_iUnion.mpr ⟨n,mem_iInter₂.mpr (fun k hk => hn k hk)⟩
  refine (measure_mono_ae hs).trans ?_
  rw [hm.measure_iUnion,liminf_eq_iSup_iInf_of_nat]
  exact iSup_mono fun n => le_iInf₂ fun m hnm => measure_mono (iInter₂_subset m hnm)

private theorem liminf_rpow (F : ℕ → ℝ≥0∞) (hp : 0 < p) :
    (liminf F atTop) ^ p = liminf (fun n => F n ^ p) atTop := by
  have hs := ENNReal.strictMono_rpow_of_pos hp
  have hi := (ENNReal.rpow_left_bijective hp.ne').2
  exact (hs.orderIsoOfSurjective _ hi).liminf_apply

theorem two_fatou (hp : 0 < p)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => (‖F n x‖₊ : ℝ)) atTop (𝓝 (‖f x‖₊ : ℝ))) :
    two μ f p ≤ liminf (fun n => two μ (F n) p) atTop := by
  let G (n : ℕ) (a : ℝ) := ENNReal.ofReal a * distribution μ (F n) a ^ (2/p)
  have hm (n) : Measurable (G n) :=
    ENNReal.measurable_ofReal.mul ((antitone_distribution μ (F n)).measurable.pow_const _)
  have hq : 0 < 2/p := by positivity
  have ht (a : ℝ) : ENNReal.ofReal a * distribution μ f a ^ (2/p) ≤
      liminf (fun n => G n a) atTop := by
    unfold G
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top,← liminf_rpow _ hq]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (distribution_liminf h a) hq.le) _
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2),liminf_rpow _ (by norm_num : (0:ℝ) < 2)]
  simp only [ENNReal.rpow_two,two_sq_distribution μ _ hp]
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  exact mul_le_mul_right ((lintegral_mono ht).trans (lintegral_liminf_le hm)) _

theorem two_le_liminf {V : Type*} [SeminormedAddCommGroup V] {v : X → V} {u : ℕ → X → V}
    (hp : 0 < p) (h : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    two μ v p ≤ liminf (fun n => two μ (u n) p) atTop :=
  two_fatou hp (h.mono fun _ hx => hx.norm)

theorem two_mono_distribution {Y G : Type*} [MeasurableSpace Y] [NNNorm G]
    {ν : Measure Y} {g : Y → G} {C : ℝ≥0∞} (hp : 0 < p)
    (h : ∀ a : ℝ, 0 < a → distribution μ f a ≤ C * distribution ν g a) :
    two μ f p ≤ C ^ (1 / p) * two ν g p := by
  have hq : 0 ≤ 2/p := by positivity
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2),ENNReal.rpow_two,
    ENNReal.rpow_two,mul_pow,← ENNReal.rpow_mul_natCast,
    show (1/p) * (↑(2:ℕ) : ℝ) = 2/p by push_cast; ring,
    two_sq_distribution μ f hp,two_sq_distribution ν g hp,mul_left_comm]
  apply mul_le_mul_right
  have hm : Measurable (fun a : ℝ => ENNReal.ofReal a * distribution ν g a ^ (2/p)) :=
    ENNReal.measurable_ofReal.mul ((antitone_distribution ν g).measurable.pow_const _)
  rw [← lintegral_const_mul _ hm]
  apply setLIntegral_mono' measurableSet_Ioi
  intro a ha
  rw [mul_left_comm,← ENNReal.mul_rpow_of_nonneg _ _ hq]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (h a ha) hq) _

end Curvature.Lorentz
