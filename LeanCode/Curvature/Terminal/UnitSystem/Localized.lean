import Curvature.Analysis.RadialCutoff
import Curvature.Terminal.PerturbedDivergence
import Curvature.Terminal.UnitSystem.Columns

/-!
# One cutoff derivative

Step 2 of `st:terminal-all:elliptic-step`. The radial cutoff between two
concentric balls localizes a derivative of order `m` of a column. The
right sides of the divergence and of the curl are multiplied by the
cutoff, and each derivative of the cutoff costs the inverse distance of
the radii. The compact estimate for a perturbed divergence bounds the
full gradient on the inner ball. The list of products and the constant
depend on `m` only.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open Harmonic.ExteriorChart.Orders (Terms Valid Box cost cost_nonneg)
open Calculus.ProductDerivative (Index Field Word Data Expression ordered)
open PerturbedDivergence (partials curl perturbed ball_perturbation)
open RadialCutoff (c₀ c₀_ge)
open RicciCoordinates (part)
open Weighted (vol)

/-- The cutoff between the balls of radii `s` and `t`. -/
def cut (s t : ℝ) : X → ℝ := RadialCutoff.η (0 : Sobolev.Domain 3) s t

section Cut

variable {s t : ℝ} (hs : 0 < s) (hst : s < t)
include hs hst

theorem cut_smooth : ContDiff ℝ ∞ (cut s t) :=
  (radial_cutoff (.inr rfl) (0 : Sobolev.Domain 3) hs hst).1

theorem cut_support : IsCompact (tsupport (cut s t)) ∧ tsupport (cut s t) ⊆ ball 0 t :=
  ⟨(radial_cutoff (.inr rfl) (0 : Sobolev.Domain 3) hs hst).2.1,
    (radial_cutoff (.inr rfl) (0 : Sobolev.Domain 3) hs hst).2.2.1⟩

theorem cut_abs (x : X) : |cut s t x| ≤ 1 := by
  have h : cut s t x ∈ Icc (0:ℝ) 1 :=
    (radial_cutoff (.inr rfl) (0 : Sobolev.Domain 3) hs hst).2.2.2.1 x
  exact abs_le.mpr ⟨by linarith [h.1],h.2⟩

theorem cut_one : EqOn (cut s t) (fun _ => 1) (ball 0 s) :=
  (radial_cutoff (.inr rfl) (0 : Sobolev.Domain 3) hs hst).2.2.2.2.1

theorem cut_part (a : Index) (x : X) : |part a (cut s t) x| ≤ c₀ * (t-s)⁻¹ := by
  have h := ((radial_cutoff (.inr rfl) (0 : Sobolev.Domain 3) hs hst).2.2.2.2.2 x).1
  exact (PiLp.norm_apply_le (Extension.Ball.Density.D₁
    (RadialCutoff.η (0 : Sobolev.Domain 3) s t) x) a).trans h

end Cut

/-- The localized column. -/
def localized (s t : ℝ) (V : Spatial → X → ℝ) (x : X) (b : Spatial) : ℝ := cut s t x * V b x

variable {s t : ℝ} {V : Spatial → X → ℝ}

theorem localized_partials (hs : 0 < s) (hst : s < t) {x : X}
    (hV : ∀ b, DifferentiableAt ℝ (V b) x) (a b : Spatial) :
    partials (localized s t V) a b x =
      part a (cut s t) x * V b x + cut s t x * part a (V b) x :=
  directional_product_extension
    ((cut_smooth hs hst).contDiffAt.differentiableAt (by simp)) (hV b) _

theorem entry_norm (B : Matrix (Fin 3) (Fin 3) ℝ) (a b : Spatial) : |B a b| ≤ ‖B‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs,frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun k => B a k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun m => ∑ k, B m k ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))

theorem norm_entries (B : Matrix (Fin 3) (Fin 3) ℝ) : ‖B‖ ≤ ∑ a, ∑ b, |B a b| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [frobenius_norm_sq,← Fintype.sum_prod_type (f := fun p : Spatial × Spatial => B p.1 p.2 ^ 2),
    ← Fintype.sum_prod_type (f := fun p : Spatial × Spatial => |B p.1 p.2|)]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun p : Spatial × Spatial => |B p.1 p.2|) (fun _ _ => abs_nonneg _)

/-- The full gradient on the inner ball is controlled by the localized one. -/
theorem inner_gradient (hs : 0 < s) (hst : s < t)
    (hV : ∀ b, ∀ x ∈ ball (0:X) t, DifferentiableAt ℝ (V b) x) (a b : Spatial) :
    eLpNorm (part a (V b)) 2 (vol (Weighted.ball s)) ≤
      eLpNorm (PerturbedDivergence.gradient (localized s t V)) 2 (volume.restrict (ball 0 t)) := by
  have hsub : (Weighted.ball s : Set X) ⊆ ball 0 t := (ball_eq s).le.trans (ball_subset_ball hst.le)
  refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hsub))
  refine eLpNorm_mono_ae ?_
  filter_upwards [ae_restrict_mem (Weighted.ball s).isOpen.measurableSet] with x hx
  have hx' : x ∈ ball (0:X) s := (ball_eq s).le hx
  have h₁ : cut s t =ᶠ[𝓝 x] fun _ => 1 :=
    (isOpen_ball.eventually_mem hx').mono fun _ hy => cut_one hs hst hy
  have h₀ : part a (cut s t) x = 0 := by
    rw [part,h₁.fderiv_eq,fderiv_const_apply,zero_apply]
  have he : part a (V b) x = PerturbedDivergence.gradient (localized s t V) x a b := by
    change _ = partials (localized s t V) a b x
    rw [localized_partials hs hst (fun b => hV b x (hsub hx)),h₀,h₁.eq_of_nhds,zero_mul,zero_add,
      one_mul]
  rw [he]
  exact entry_norm _ _ _

/-- The compact estimate for one column with prescribed right sides. The
functions `P`, `S` bound the right sides and the column. -/
theorem localized_gradient (hs : 0 < s) (hst : s < t) {G : X → Matrix (Fin 3) (Fin 3) ℝ}
    (hG : ContDiffOn ℝ ∞ G (ball 0 t)) (hb : ∀ x ∈ ball (0:X) t, ‖G x - 1‖ ≤ 1/2)
    (hV : ∀ b, ContDiffOn ℝ ∞ (V b) (ball 0 t)) {f : X → ℝ} {e : Spatial → Spatial → X → ℝ}
    (hf : ∀ x ∈ ball (0:X) t, ∑ a, ∑ b, G x a b * part a (V b) x = f x)
    (he : ∀ x ∈ ball (0:X) t, ∀ a b, part a (V b) x - part b (V a) x = e a b x)
    {P : X → ℝ} (hP : ∀ x ∈ ball (0:X) t, |f x| ≤ P x) (hP' : ∀ x ∈ ball (0:X) t, ∀ a b,
      |e a b x| ≤ P x) :
    eLpNorm (PerturbedDivergence.gradient (localized s t V)) 2 (volume.restrict (ball 0 t)) ≤
      ENNReal.ofReal (72*c₀) * eLpNorm (fun x => P x + (t-s)⁻¹ * ∑ b, |V b x|) 2
        (volume.restrict (ball 0 t)) := by
  have hc := c₀_ge
  have hd : 0 ≤ (t-s)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hst.le)
  have hw : ContDiffOn ℝ ∞ (localized s t V) (ball 0 t) :=
    contDiffOn_pi.mpr fun b => (cut_smooth hs hst).contDiffOn.mul (hV b)
  have hK : Sobolev.CompactIn (ball 0 t) (localized s t V) := by
    obtain ⟨h₁,h₂⟩ := cut_support hs hst
    refine ⟨_,h₁,h₂,fun x _ hx => ?_⟩
    funext b
    rw [localized,image_eq_zero_of_notMem_tsupport hx,zero_mul]
    rfl
  have hdiff (x : X) (hx : x ∈ ball (0:X) t) (b : Spatial) : DifferentiableAt ℝ (V b) x :=
    ((hV b).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hGb (x : X) (hx : x ∈ ball (0:X) t) (a b : Spatial) : |G x a b| ≤ 2 := by
    have h₁ : |(1 : Matrix (Fin 3) (Fin 3) ℝ) a b| ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> norm_num
    have h₂ := (entry_norm (G x - 1) a b).trans (hb x hx)
    rw [show G x a b = (G x - 1) a b + (1 : Matrix (Fin 3) (Fin 3) ℝ) a b by
      rw [Matrix.sub_apply]; ring]
    linarith [abs_add_le ((G x - 1) a b) ((1 : Matrix (Fin 3) (Fin 3) ℝ) a b)]
  let S (x : X) : ℝ := ∑ b, |V b x|
  have hS (x : X) : 0 ≤ S x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hVS (x : X) (b : Spatial) : |V b x| ≤ S x :=
    Finset.single_le_sum (f := fun b => |V b x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  have hcut (x : X) (a b : Spatial) : |part a (cut s t) x * V b x| ≤ c₀ * ((t-s)⁻¹ * S x) := by
    rw [abs_mul]
    refine (mul_le_mul (cut_part hs hst a x) (hVS x b) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have h₁ : ∀ x ∈ ball (0:X) t,
      ‖perturbed G (localized s t V) x‖ ≤ (18*c₀) * ‖P x + (t-s)⁻¹ * S x‖ := by
    intro x hx
    have hPx : 0 ≤ P x := (abs_nonneg _).trans (hP x hx)
    have hdS := mul_nonneg hd (hS x)
    rw [Real.norm_of_nonneg (add_nonneg hPx hdS),Real.norm_eq_abs]
    have hsum : perturbed G (localized s t V) x =
        (∑ a, ∑ b, G x a b * (part a (cut s t) x * V b x)) + cut s t x * f x := by
      rw [perturbed,← hf x hx,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [localized_partials hs hst (hdiff x hx)]
      ring
    rw [hsum]
    have hh : |∑ a, ∑ b, G x a b * (part a (cut s t) x * V b x)| ≤
        18 * (c₀ * ((t-s)⁻¹ * S x)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun b _ => ?_)).trans_eq
        (b := ∑ _a : Spatial, ∑ _b : Spatial, 2 * (c₀ * ((t-s)⁻¹ * S x))) ?_
      · rw [abs_mul]
        exact mul_le_mul (hGb x hx a b) (hcut x a b) (abs_nonneg _) (by norm_num)
      · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        ring
    have hh' : |cut s t x * f x| ≤ P x := by
      rw [abs_mul]
      exact (mul_le_mul (cut_abs hs hst x) (hP x hx) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    refine (abs_add_le _ _).trans ((add_le_add hh hh').trans ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hPx]
  have h₂ : ∀ x ∈ ball (0:X) t,
      ‖curl (localized s t V) x‖ ≤ (18*c₀) * ‖P x + (t-s)⁻¹ * S x‖ := by
    intro x hx
    have hPx : 0 ≤ P x := (abs_nonneg _).trans (hP x hx)
    have hdS := mul_nonneg hd (hS x)
    rw [Real.norm_of_nonneg (add_nonneg hPx hdS)]
    refine (norm_entries _).trans ?_
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_).trans_eq
      (b := ∑ _a : Spatial, ∑ _b : Spatial, 2 * c₀ * (P x + (t-s)⁻¹ * S x)) ?_
    · change |partials (localized s t V) a b x - partials (localized s t V) b a x| ≤ _
      rw [localized_partials hs hst (hdiff x hx),localized_partials hs hst (hdiff x hx)]
      have hr : part a (cut s t) x * V b x + cut s t x * part a (V b) x -
          (part b (cut s t) x * V a x + cut s t x * part b (V a) x) =
          (part a (cut s t) x * V b x + -(part b (cut s t) x * V a x)) +
            cut s t x * e a b x := by
        rw [← he x hx a b]
        ring
      rw [hr]
      have hh' : |cut s t x * e a b x| ≤ P x := by
        rw [abs_mul]
        exact (mul_le_mul (cut_abs hs hst x) (hP' x hx a b) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have hh := (abs_add_le (part a (cut s t) x * V b x) (-(part b (cut s t) x * V a x))).trans
        (add_le_add (hcut x a b) ((abs_neg _).le.trans (hcut x b a)))
      refine (abs_add_le _ _).trans ((add_le_add hh hh').trans ?_)
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hPx]
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring
  have hm := (ae_restrict_mem (μ := (volume : Measure X)) (measurableSet_ball (x := 0) (ε := t)))
  have e₁ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) (hm.mono h₁)
  have e₂ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) (hm.mono h₂)
  refine (ball_perturbation hG hb hw hK).trans ?_
  refine (mul_le_mul_right (add_le_add e₁ e₂) 2).trans ?_
  rw [← two_mul,← mul_assoc,← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [show (2:ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end Curvature.Terminal.UnitSystem
