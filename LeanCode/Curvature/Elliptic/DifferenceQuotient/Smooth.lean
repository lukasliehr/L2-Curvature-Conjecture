import Curvature.Elliptic.DifferenceQuotient.Flux
import Curvature.Sobolev.LocalTools
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Smooth interior Hessian estimate

Part 3, Lemma 11.30, Step 2 and the smooth estimate in Step 3. No
derivative of the right-hand side is needed. The coefficient is smooth
on the open domain and its quantitative bounds hold only on the compact
test support. The Hessian consists of all ordered entries.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient

open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K : Set (Domain d)} {x : Domain d}
    {v η : Domain d → ℝ} {q : Domain d → Coefficient d} {a b L M : ℝ}

section Norms

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure Y} {f g : Y → E}

def size (f : Y → E) (μ : Measure Y) := (eLpNorm f 2 μ).toReal

theorem size_nonneg (f : Y → E) (μ : Measure Y) : 0 ≤ size f μ := ENNReal.toReal_nonneg

theorem size_square [InnerProductSpace ℝ E] (hf : MemLp f 2 μ) :
    size f μ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂μ := by
  rw [size, ← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy, real_inner_self_eq_norm_sq]

theorem size_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    size (f+g) μ ≤ size f μ + size g μ := by
  rw [size, size, size, ← Lp.norm_toLp _ (hf.add hg), ← Lp.norm_toLp f hf,
    ← Lp.norm_toLp g hg, MemLp.toLp_add]
  exact norm_add_le _ _

theorem size_D (hf : MemLp f 2 μ) {h : Y → ℝ} (hh : MemLp h 2 μ)
    {A : ℝ} (ha : 0 ≤ A) :
    size (fun x ↦ ‖h x‖ + A*‖f x‖) μ ≤ size h μ + A*size f μ := by
  have he := size_add hh.norm (hf.norm.const_smul A)
  simpa only [size, eLpNorm_norm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_of_nonneg ha,
    ENNReal.toReal_ofReal ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using! he

end Norms

def cutoffTest (j : Fin d) (η v : Domain d → ℝ) (x : Domain d) : ℝ :=
  η x * (η x * coord j v x)

theorem cutoffTest_support (j : Fin d) (η v : Domain d → ℝ) :
    tsupport (cutoffTest j η v) ⊆ tsupport η := tsupport_mul_subset_left

theorem cutoffTest_smooth (hη : ContDiff ℝ ∞ η) (hv : ContDiff ℝ ∞ v) (j : Fin d) :
    ContDiff ℝ ∞ (cutoffTest j η v) := hη.mul (hη.mul (coord_smooth hv j))

theorem cutoffTest_gradient (hη : ContDiff ℝ ∞ η) (hv : ContDiff ℝ ∞ v) (j : Fin d) (x : Domain d) :
    gradient (cutoffTest j η v) x =
      η x ^ 2 • row j v x + (2*η x*gradient v x j) • gradient η x := by
  have hd := hη.differentiable (by simp) x
  have hw := (coord_smooth hv j).differentiable (by simp) x
  apply PiLp.ext
  intro i
  change fderiv ℝ (cutoffTest j η v) x (axis i) =
    η x ^ 2 * fderiv ℝ (coord j v) x (axis i) +
      (2*η x*coord j v x) * fderiv ℝ η x (axis i)
  unfold cutoffTest
  rw [fderiv_fun_mul hd (hd.fun_mul hw)]
  change (η x • fderiv ℝ (fun y ↦ η y * coord j v y) x +
    (η x * coord j v x) • fderiv ℝ η x) (axis i) = _
  rw [fderiv_fun_mul hd hw]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- All quantitative assumptions used in the smooth estimate. -/
structure Bounds (q : Domain d → Coefficient d) (η : Domain d → ℝ)
    (K : Set (Domain d)) (a b L M : ℝ) : Prop where
  positive : 0 < a
  order : a ≤ b
  d_nonneg : 0 ≤ L
  cutoff_nonneg : 0 ≤ M
  symmetry : ∀ x ∈ K, (q x).IsSymm
  elliptic : ∀ x ∈ K, ∀ w : Domain d, a * ‖w‖ ^ 2 ≤ ⟪euclideanOperator (q x) w,w⟫ ∧
    ⟪euclideanOperator (q x) w,w⟫ ≤ b * ‖w‖ ^ 2
  derivative : ∀ x ∈ K, ∀ y, ‖fderiv ℝ q x y‖ ≤ L * ‖y‖
  support : tsupport η ⊆ K
  range : ∀ x ∈ K, η x ∈ Icc (0:ℝ) 1
  gradient : ∀ x ∈ K, ‖DifferenceQuotient.gradient η x‖ ≤ M

variable (hK : IsCompact K) (hsub : K ⊆ Ω) (hq : ContDiffOn ℝ ∞ q Ω)
    (hη : ContDiff ℝ ∞ η) (hb : Bounds q η K a b L M) (hv : ContDiff ℝ ∞ v)

include hK hsub hq hη hb hv in
theorem smooth_row (j : Fin d) :
    (∫ x in K, ‖η x • row j v x‖ ^ 2) ≤ factor a b ^ 2 *
      ∫ x in K, (‖divergence (flux q v) x‖ + (L+M)*‖gradient v x‖) ^ 2 := by
  let F := flux q v
  let w := cutoffTest j η v
  have hw : ContDiff ℝ ∞ w := cutoffTest_smooth hη hv j
  have hs : tsupport w ⊆ K := (cutoffTest_support _ _ _).trans hb.support
  let ψ : 𝓓(Ω, ℝ) := ⟨w, hw, hK.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hsub⟩
  have hF := flux_smooth hq hv
  have he : (∫ x in K, ⟪coord j F x, gradient w x⟫) =
      ∫ x in K, divergence F x * coord j w x :=
    differentiated_divergence hF ψ hs hK hsub j
  have hu := (gradient_smooth hv).continuous
  have hr := ((divergence_smooth hF).continuousOn.mono hsub)
  have hl := (((coord_smoothOn hF j).continuousOn.mono hsub).inner (𝕜 := ℝ)
    (gradient_smooth hw).continuous.continuousOn).integrableOn_compact (μ := volume) hK
  have hi := (hr.mul (coord_smooth hw j).continuous.continuousOn).integrableOn_compact
    (μ := volume) hK
  have hp := ((hr.norm.add (continuousOn_const (c := L+M) |>.mul hu.norm.continuousOn)).pow 2)
    |>.integrableOn_compact (μ := volume) hK
  have hleft := ((hη.continuous.smul (row_smooth hv j).continuous).norm.pow 2).continuousOn
    |>.integrableOn_compact (μ := volume) hK
  calc
    _ ≤ ∫ x in K, factor a b ^ 2 * (‖divergence F x‖ + (L+M)*‖gradient v x‖) ^ 2 +
        2/a * (⟪coord j F x, gradient w x⟫ - divergence F x * coord j w x) := by
      refine setIntegral_mono_on hleft
        ((Integrable.const_mul hp _).add ((Integrable.sub hl hi).const_mul _)) hK.measurableSet ?_
      intro x hx
      have hd : ‖coord j q x‖ ≤ L :=
        (hb.derivative x hx (axis j)).trans_eq (by simp)
      have h := pointwise_energy (hb.symmetry _ hx) hb.positive hb.order hb.d_nonneg hb.cutoff_nonneg
        (hb.elliptic _ hx) hd j (gradient v x) (row j v x) (gradient η x)
        (hb.gradient _ hx) (η x) (divergence F x) (hb.range _ hx)
      have hT : coord j w x = gradient w x j := rfl
      dsimp only [F, Pi.add_apply, Pi.sub_apply]
      rw [coord_flux hq hv (hsub hx), hT, show gradient w x = _ from cutoffTest_gradient hη hv j x]
      exact h
    _ = _ := by
      erw [integral_add (Integrable.const_mul hp _) ((Integrable.sub hl hi).const_mul _),
        integral_const_mul, integral_const_mul, integral_sub hl hi, he, sub_self, mul_zero, add_zero]
      rfl

/-- The open set used in the interior estimate. -/
def plateau (η : Domain d → ℝ) : Opens (Domain d) :=
  ⟨interior {x | η x = 1}, isOpen_interior⟩

theorem plateau_one (h : x ∈ plateau η) : η x = 1 := interior_subset (s := {x | η x = 1}) h

theorem plateau_subset (h : tsupport η ⊆ K) : (plateau η : Set (Domain d)) ⊆ K := by
  intro x hx
  exact h (subset_tsupport _ (show η x ≠ 0 from (plateau_one hx).symm ▸ one_ne_zero))

theorem mem_gradient (hv : ContDiff ℝ ∞ v) (hK : IsCompact K) :
    MemLp (gradient v) 2 (volume.restrict K) :=
  memLp_two_of_continuousOn (gradient_smooth hv).continuous.continuousOn Subset.rfl hK

theorem mem_hessian (hv : ContDiff ℝ ∞ v) (hK : IsCompact K) (h : tsupport η ⊆ K) :
    MemLp (hessian v) 2 (volume.restrict (plateau η : Set (Domain d))) :=
  (memLp_two_of_continuousOn (μ := volume) (hessian_smooth hv).continuous.continuousOn
    Subset.rfl hK).mono_measure (Measure.restrict_mono_set _ (plateau_subset h))

theorem mem_divergence (hv : ContDiff ℝ ∞ v) (hq : ContDiffOn ℝ ∞ q Ω)
    (hK : IsCompact K) (hsub : K ⊆ Ω) :
    MemLp (divergence (flux q v)) 2 (volume.restrict K) :=
  memLp_two_of_continuousOn (divergence_smooth (flux_smooth hq hv)).continuousOn hsub hK

include hK hsub hq hη hb hv in
theorem smooth_estimate :
    size (hessian v) (volume.restrict (plateau η : Set (Domain d))) ≤
      constant d a b * (size (divergence (flux q v)) (volume.restrict K) +
        (L+M)*size (gradient v) (volume.restrict K)) := by
  let μ := (volume : Measure (Domain d)).restrict K
  let V := (plateau η : Set (Domain d))
  let D := fun x ↦ ‖divergence (flux q v) x‖ + (L+M)*‖gradient v x‖
  let U := fun j x ↦ ‖η x • row j v x‖ ^ 2
  have hU (j : Fin d) : Integrable (U j) μ :=
    ((hη.continuous.smul (row_smooth hv j).continuous).norm.pow 2).continuousOn.integrableOn_compact hK
  have hsum : Integrable (fun x ↦ ∑ j, U j x) μ :=
    integrable_finsetSum _ (fun j _ ↦ hU j)
  have he : (∫ x in V, ‖hessian v x‖ ^ 2) = ∫ x in V, ∑ j, U j x := by
    refine setIntegral_congr_fun (plateau η).isOpen.measurableSet ?_
    intro x hx
    dsimp only [U]
    rw [gradient_norm_sq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [plateau_one hx, one_smul]; rfl
  have hi := mem_divergence hv hq hK hsub
  have hg := mem_gradient hv hK
  have hm : MemLp D 2 μ := hi.norm.add (hg.norm.const_smul (L+M))
  have hs : size (hessian v) (volume.restrict V) ^ 2 ≤ d * (factor a b ^ 2 * size D μ ^ 2) := by
    rw [size_square (mem_hessian hv hK hb.support), he, size_square hm]
    refine (integral_mono_measure (Measure.restrict_mono_set _ (plateau_subset hb.support))
      (.of_forall fun x ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) hsum).trans ?_
    rw [integral_finsetSum _ (fun j _ ↦ hU j)]
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ ↦ smooth_row hK hsub hq hη hb hv j)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hh
    simpa only [Real.norm_eq_abs, sq_abs] using! hh
  have ha := factor_nonneg a b
  have hd := size_nonneg D μ
  have hd' : (d:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) d
  have ht : size (hessian v) (volume.restrict V) ≤ constant d a b * size D μ := by
    apply le_of_sq_le_sq _ (by unfold constant; positivity)
    rw [constant, mul_pow, mul_pow, mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_right hd' (by positivity))
  exact ht.trans (mul_le_mul_of_nonneg_left
    (size_D hg hi (add_nonneg hb.d_nonneg hb.cutoff_nonneg)) (by unfold constant; positivity))

end Curvature.Elliptic.DifferenceQuotient
