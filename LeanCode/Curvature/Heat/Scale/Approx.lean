import Curvature.Heat.Scale.Truncated
import Curvature.Heat.Scale.Integral

/-!
# Cauchy control of the approximate preimages

Lemma 49.3(2). Work with the unnormalized preimage and divide
by the positive scalar integral only after taking its limit.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology ComplexOrder InnerProductSpace
noncomputable section

namespace Curvature.Heat.Scale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsPositiveContraction R)
    (hi : Function.Injective R)
    {a b s t : ℝ}

open Interpolation (c c_pos)

theorem power_square (hs : s ∈ Ioo (0:ℝ) 1) :
    symbol (s/2) * symbol (s/2) = symbol s := by
  rw [symbol_mul (half_pos hs.1).le (half_pos hs.1).le,add_halves]

theorem D_image (hs : s ∈ Ioo (0:ℝ) 1) (x : H) (n : ℕ) :
    D hR s (power hR (s/2) x) n = (⟪x,hR.calculus (g s n) x⟫_ℂ).re := by
  have he : g s n = symbol (s/2) * (k s n * symbol (s/2)) := by
    rw [mul_comm (k s n),← mul_assoc,power_square hs]
    rfl
  rw [D,he,map_mul,map_mul]
  have hh := (power_symm hR (s/2)).isSymmetric x (hR.calculus (k s n) (power hR (s/2) x))
  exact congrArg Complex.re hh

def approx (s : ℝ) (x : H) (n : ℕ) :=
  power hR (s/2) (hR.calculus (k s n) x)

theorem approx_apply (hs : s ∈ Ioo (0:ℝ) 1) (x : H) (n : ℕ) :
    power hR (s/2) (approx hR s x n) = hR.calculus (g s n) x := by
  rw [g,← power_square hs,map_mul,map_mul]
  rfl

theorem difference (hs : s ∈ Ioo (0:ℝ) 1) (x : H) {m n : ℕ} (hmn : n ≤ m) :
    ‖approx hR s x m - approx hR s x n‖ ^ 2 ≤ c s * (D hR s x m - D hR s x n) := by
  let f := k s m - k s n
  let a := symbol (s/2) * f
  have he : a * a ≤ c s • f := by
    rw [show a*a = symbol s * (f*f) by unfold a; rw [← power_square hs]; ring]
    intro y
    change symbol s y * ((k s m y - k s n y)*(k s m y - k s n y)) ≤ c s * (k s m y - k s n y)
    rw [← sq]
    exact difference_bound hs hmn y
  have hh := (Complex.le_def.mp (hR.inner_calculus_mono he x)).1
  have ha : hR.calculus a x = approx hR s x m - approx hR s x n := by
    unfold a f
    rw [map_mul,map_sub]
    change power hR (s/2) (hR.calculus (k s m) x - hR.calculus (k s n) x) = _
    rw [map_sub]
    rfl
  rw [hR.inner_calculus_sq,Complex.ofReal_re,ha,map_smul,smul_apply] at hh
  have hb : ⟪x, c s • hR.calculus f x⟫_ℂ = c s • ⟪x, hR.calculus f x⟫_ℂ :=
    inner_smul_real_right x (hR.calculus f x) _
  rw [hb,Complex.smul_re] at hh
  unfold f at hh
  rw [map_sub,sub_apply,inner_sub_right,Complex.sub_re] at hh
  exact hh

include hi
theorem approx_cauchy (hs : s ∈ Ioo (0:ℝ) 1) {x : H}
    (hx : (pair hR hi).size s x < ⊤) : CauchySeq (approx hR s x) := by
  let l := ((pair hR hi).size s x ^ 2).toReal
  have hfin : (pair hR hi).size s x ^ 2 ≠ ⊤ := (ENNReal.pow_lt_top hx).ne
  have ht : Tendsto (D hR s x) atTop (𝓝 l) := by
    have hh := (ENNReal.tendsto_toReal hfin).comp (cost_limit hR hi s x)
    simpa only [Function.comp_def,ENNReal.toReal_ofReal (D_nonneg hR s x _)] using hh
  have hu (m : ℕ) : D hR s x m ≤ l :=
    ge_of_tendsto ht ((eventually_ge_atTop m).mono fun _ hm => D_mono hR s x hm)
  refine cauchySeq_of_le_tendsto_0' (fun n => √(c s * (l - D hR s x n))) ?_ ?_
  · intro n m hnm
    rw [dist_comm,dist_eq_norm]
    exact Real.le_sqrt_of_sq_le ((difference hR hs x hnm).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (hu m) le_rfl) (c_pos hs).le))
  · simpa using ((tendsto_const_nhds.sub ht : Tendsto (fun n => l-D hR s x n) atTop
      (𝓝 (l-l))).const_mul (c s)).sqrt

end Curvature.Heat.Scale
