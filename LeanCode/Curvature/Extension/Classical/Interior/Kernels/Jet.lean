import Curvature.Extension.Classical.Interior.Holder.Jet
import Curvature.Extension.Classical.Interior.Kernels.FarField

/-!
# Directional derivative and cutoff bounds for the separated field

An m-th directional derivative uses m slots of the full iterated
derivative. For an additional derivative of order l, the sum of the
indices falling on the cutoff and on the kernel is l. The two kernels
have singularity orders q = 1, 2 and the respective target orders
l ≤ 2, 1, so q+l never exceeds three.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior.Kernels

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {m q : ℕ} {f : X → F}
    {σ : Fin m → X}

theorem finite_le (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl n

theorem smooth_jet (hf : ContDiff ℝ ∞ f) (σ : Fin m → X) : ContDiff ℝ ∞ (jet σ f) :=
  contDiff_iff_contDiffAt.mpr fun _ => Holder.jet_contDiffAt hf.contDiffAt σ

theorem jet_derivative (hf : ContDiff ℝ ∞ f) (hσ : UnitDirections σ) (n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ n (jet σ f) x‖ ≤ ‖iteratedFDeriv ℝ (m + n) f x‖ := by
  induction m generalizing n with
  | zero =>
    have he : jet σ f = f := funext fun _ => iteratedFDeriv_zero_apply σ
    rw [he, zero_add]
  | succ m ih =>
    let τ : Fin m → X := Fin.tail σ
    have hu : UnitDirections τ := fun i => hσ i.succ
    have he : jet σ f = fun y => fderiv ℝ (jet τ f) y (σ 0) := by
      funext y
      rw [Holder.jet_step hf.contDiffAt]
      exact congrArg (fun v => jet v f y) (Fin.cons_self_tail σ).symm
    rw [he]
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ (jet τ f)) x :=
      ((smooth_jet hf τ).fderiv_right (by simp)).contDiffAt
    refine (norm_iteratedFDeriv_clm_apply_const hd (finite_le n)).trans ?_
    rw [norm_iteratedFDeriv_fderiv, show m + 1 + n = m + (n + 1) by omega]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hσ 0)).trans (ih hu (n + 1))

def jetCost (m : ℕ) (D : ℝ) (C : ℕ → ℝ) : ℝ :=
  ∑ l ∈ Finset.range 3, ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * D * C (m + (l-i))

theorem jetCost_nonneg (m : ℕ) {D : ℝ} (hD : 0 ≤ D) {C : ℕ → ℝ} (hC : ∀ i, 0 ≤ C i) :
    0 ≤ jetCost m D C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (hC _)

theorem cutoff_jet_bound {b E D : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hE : 0 ≤ E)
    (hD : 0 ≤ D) {C : ℕ → ℝ} (hC : ∀ i, 0 ≤ C i)
    {μ : X → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hd : ∀ l : ℕ, l ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ l μ x‖ ≤ D * (b ^ l)⁻¹)
    (hf : ContDiff ℝ ∞ f)
    (hk : ∀ n : ℕ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C n * (b ^ (q + n))⁻¹ * E)
    (hσ : UnitDirections σ) {l : ℕ} (hl : l ≤ 2) (hq : q + l ≤ 3) (x : X) :
    ‖iteratedFDeriv ℝ l (fun y => μ y • jet σ f y) x‖ ≤
      jetCost m D C * (b ^ (m+3))⁻¹ * E := by
  let W (j : ℕ) := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * D * C (m + (j-i))
  have hw : W l ≤ jetCost m D C :=
    Finset.single_le_sum (f := W) (fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (hC _))
      (Finset.mem_range.mpr (by omega : l < 3))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (b ^ (m+3))⁻¹)) hE)
  unfold W
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_iteratedFDeriv_smul_le hμ (smooth_jet hf σ) x (finite_le l)).trans
    (Finset.sum_le_sum fun i hi => ?_)
  have hil : i ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hc := hC (m + (l - i))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hd i (hil.trans hl) x) (Nat.cast_nonneg _))
    ((jet_derivative hf hσ _ x).trans (hk _ x)) (norm_nonneg _) (by positivity)).trans ?_
  have hpow : (b ^ i)⁻¹ * (b ^ (q + (m + (l-i))))⁻¹ ≤ (b ^ (m + 3))⁻¹ := by
    rw [← mul_inv, ← pow_add]
    exact inv_anti₀ (by positivity) (pow_le_pow_of_le_one hb.le hb' (by omega))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (l.choose i : ℝ) * D * C (m + (l-i)) by positivity)) hE)

theorem post_bound (L : F →L[ℝ] G) (hf : ContDiff ℝ ∞ f) {b E : ℝ} {C : ℕ → ℝ}
    (hk : ∀ n : ℕ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C n * (b ^ (q + n))⁻¹ * E)
    (n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ n (L ∘ f) x‖ ≤ (‖L‖ * C n) * (b ^ (q + n))⁻¹ * E := by
  refine (L.norm_iteratedFDeriv_comp_left hf.contDiffAt (finite_le n)).trans
    ((mul_le_mul_of_nonneg_left (hk _ _) (norm_nonneg _)).trans_eq ?_)
  simp only [mul_assoc]

end Curvature.Extension.Classical.Interior.Kernels
