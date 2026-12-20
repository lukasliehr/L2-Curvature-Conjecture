import Curvature.Harmonic.Difference
import Curvature.Elliptic.Space

/-!
# The two interpolation bounds for a first difference

Lemma 17.32 (`sc:harmonic:ricci-flat-smooth`), Step 3 for m = 1.
The ordered scalar jet determines an element of the elliptic space X.
Its product estimate and the L⁶ inequality for its gradient both apply
to the given representatives, with the same Hessian size.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.RicciCoordinates.Difference

theorem three_of_two_six {μ : Measure (X 3)} {u : Scalar} (h₂ : MemLp u 2 μ) (h₆ : MemLp u 6 μ) :
    MemLp u 3 μ ∧ (eLpNorm u 3 μ).toReal ^ 2 ≤
      (eLpNorm u 2 μ).toReal * (eLpNorm u 6 μ).toReal := by
  haveI : ENNReal.HolderTriple 2 6 (3/2) :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have h : eLpNorm u 3 μ ^ 2 ≤ eLpNorm u 2 μ * eLpNorm u 6 μ := by
    have he := eLpNorm_norm_rpow (μ := μ) (p := 3/2) u (by norm_num : (0:ℝ) < 2)
    rw [ENNReal.ofReal_ofNat, ENNReal.div_mul_cancel (by norm_num) (by simp),
      ENNReal.rpow_two] at he
    rw [← he]
    simp only [Real.rpow_two, sq]
    simpa only [eLpNorm_norm] using!
      eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 6) (r := 3/2) h₆.1.norm h₂.1.norm
  have hfin := ENNReal.mul_lt_top h₂.2 h₆.2
  constructor
  · refine ⟨h₂.1, ?_⟩
    by_contra! htop
    have ha := h.trans_lt hfin
    simp [top_unique htop] at ha
  · simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin.ne h

theorem uniform_three {μ : Measure (X 3)} {u : ℝ → Scalar}
    (h₂ : Uniform μ 2 u) (h₆ : Uniform μ 6 u) : Uniform μ 3 u := by
  obtain ⟨A,hA,h₂⟩ := h₂
  obtain ⟨B,hB,h₆⟩ := h₆
  refine ⟨√(A * B), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [h₂,h₆] with h hh₂ hh₆
  obtain ⟨hm,hb⟩ := three_of_two_six hh₂.1 hh₆.1
  refine ⟨hm,?_⟩
  simp only [mul_one] at hh₂ hh₆ ⊢
  exact Real.le_sqrt_of_sq_le (hb.trans (mul_le_mul hh₂.2 hh₆.2 ENNReal.toReal_nonneg hA))

private theorem form_le_sum {V : Type*} [NormedAddCommGroup V]
    {G : X 3 → Elliptic.Form V} (hG : MemLp G 2 volume) :
    (eLpNorm G 2 volume).toReal ≤ ∑ i, (eLpNorm (fun x => G x i) 2 volume).toReal := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Elliptic.form_l2_sq G hG]
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg

private theorem to_elliptic {f : Scalar} {F : Fin 3 → Scalar} {H : Fin 3 → Fin 3 → Scalar}
    (J : Jet₂ f F H) :
    ∃ u : Elliptic.X ℝ ℝ, u.representative =ᵐ[volume] f ∧
      (∀ i, (fun x => u.gradient x i) =ᵐ[volume] F i) ∧
      ‖u.gradient‖ ≤ ∑ i, (eLpNorm (F i) 2 volume).toReal ∧ ‖u.hessian‖ ≤ secondSize H := by
  let G : X 3 → Elliptic.Form ℝ := fun x => WithLp.toLp 2 fun i => F i x
  let T : X 3 → Elliptic.Hessian ℝ :=
    fun x => WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => H i j x
  have hG : MemLp G 2 volume := memLp_piLp_iff.mpr J.first
  have hT : MemLp T 2 volume :=
    memLp_piLp_iff.mpr fun i => memLp_piLp_iff.mpr (J.second i)
  have hg : Elliptic.WeakGradient ⊤ f G :=
    ⟨(J.mem.locallyIntegrable (by norm_num)).locallyIntegrableOn _, J.weak₁⟩
  have ht : Elliptic.WeakHessian ⊤ f T := (Elliptic.weak_hessian_iff hg).mpr J.weak₂
  have h₆ := (Sobolev.Homogeneous.h1_l6 ℝ (G := G) J.mem J.weak₁ J.first).1
  obtain ⟨u,hf,hu,hu'⟩ := Elliptic.X.exists_of_weak ℝ h₆ hG hT hg ht
  refine ⟨u,u.representative_ae.trans hf,?_,?_,?_⟩
  · intro i
    filter_upwards [hu] with x hx using congrArg (fun v => v i) hx
  · rw [Lp.norm_def,eLpNorm_congr_ae hu]
    exact form_le_sum hG
  · rw [Lp.norm_def,eLpNorm_congr_ae hu']
    exact (form_le_sum hT).trans (sum_le_sum fun i _ => form_le_sum (hT.eval_piLp i))

private theorem elliptic_sup (u : Elliptic.X ℝ ℝ) {f : Scalar} (he : u.representative =ᵐ[volume] f)
    {A B : ℝ} (hA : ‖u.gradient‖ ≤ A) (hB : ‖u.hessian‖ ≤ B) :
    ∀ᵐ x ∂volume, ‖f x‖ ≤ Elliptic.C_X * √A * (1 + √B) := by
  filter_upwards [he] with x hx
  rw [← hx]
  calc
    ‖u.representative x‖ ≤ ‖Elliptic.X.representativeL ℝ ℝ u‖ := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (Elliptic.X.representativeL ℝ ℝ u).toBCF.norm_coe_le_norm x
    _ ≤ _ := u.product_bound.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA) Elliptic.C_X_pos.le)
      ((Real.sqrt_le_sqrt hB).trans (le_add_of_nonneg_left zero_le_one))
      (Real.sqrt_nonneg _) (mul_nonneg Elliptic.C_X_pos.le (Real.sqrt_nonneg _)))

private theorem elliptic_three (u : Elliptic.X ℝ ℝ) {f : Scalar} (i : Fin 3)
    (he : (fun x => u.gradient x i) =ᵐ[volume] f)
    {A B : ℝ} (hA : ‖u.gradient‖ ≤ A) (hB : ‖u.hessian‖ ≤ B) :
    MemLp f 3 volume ∧ (eLpNorm f 3 volume).toReal ≤ √(A * Sobolev.S₃) * (1 + √B) := by
  have h₂ : MemLp f 2 volume := ((Lp.memLp u.gradient).eval_piLp i).ae_eq he
  have h₆ : MemLp f 6 volume := (u.gradient_l6.1.eval_piLp i).ae_eq he
  have hi {p : ℝ≥0∞} (hp : MemLp (⇑u.gradient) p volume) :
      (eLpNorm f p volume).toReal ≤ (eLpNorm (⇑u.gradient) p volume).toReal := by
    rw [← eLpNorm_congr_ae he]
    exact ENNReal.toReal_mono hp.2.ne (eLpNorm_mono fun x => PiLp.norm_apply_le (u.gradient x) i)
  have hi₂ : (eLpNorm f 2 volume).toReal ≤ A :=
    (hi (Lp.memLp u.gradient)).trans hA
  have hi₆ : (eLpNorm f 6 volume).toReal ≤ Sobolev.S₃ * B := by
    refine (hi u.gradient_l6.1).trans ?_
    have h := u.sobolev.2
    rw [Elliptic.X.gradientSix,Lp.norm_toLp] at h
    exact h.trans (mul_le_mul_of_nonneg_left hB Sobolev.S₃_pos.le)
  obtain ⟨hm,hb⟩ := three_of_two_six h₂ h₆
  have ha := (norm_nonneg _).trans hA
  have h := Real.le_sqrt_of_sq_le (hb.trans (mul_le_mul hi₂ hi₆ ENNReal.toReal_nonneg ha))
  rw [← mul_assoc,Real.sqrt_mul (mul_nonneg ha Sobolev.S₃_pos.le)] at h
  exact ⟨hm,h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (Real.sqrt_nonneg _))⟩

/-- Only the L² bounds on the field and the three first derivatives are uniform.
The same nonnegative upper bound for the nine second derivatives suffices
for the supremum and for every L³ estimate. -/
theorem first_interpolation {f : ℝ → Scalar} {F : ℝ → Fin 3 → Scalar}
    {H : ℝ → Fin 3 → Fin 3 → Scalar} {B : ℝ → ℝ}
    (hjet : ∀ᶠ h in 𝓝[>] (0:ℝ), Jet₂ (f h) (F h) (H h))
    (hf : Uniform volume 2 f) (hF : ∀ i, Uniform volume 2 fun h => F h i)
    (hB : ∀ᶠ h in 𝓝[>] (0:ℝ), secondSize (H h) ≤ B h) :
    Controlled volume ⊤ (fun h => 1 + √(B h)) f ∧
      ∀ i, Controlled volume 3 (fun h => 1 + √(B h)) (fun h => F h i) := by
  choose C hC hc using hF
  let A := ∑ i, C i
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ u : Elliptic.X ℝ ℝ, u.representative =ᵐ[volume] f h ∧
      (∀ i, (fun x => u.gradient x i) =ᵐ[volume] F h i) ∧
      ‖u.gradient‖ ≤ A ∧ ‖u.hessian‖ ≤ B h := by
    filter_upwards [hjet,eventually_all.mpr hc,hB] with h J hi hsize
    obtain ⟨u,hu,hu',hg,hh⟩ := to_elliptic J
    exact ⟨u,hu,hu',hg.trans (sum_le_sum fun i _ => (hi i).2.trans_eq (mul_one _)),hh.trans hsize⟩
  constructor
  · have hs := mul_nonneg Elliptic.C_X_pos.le (Real.sqrt_nonneg A)
    refine ⟨_,hs,?_⟩
    obtain ⟨_,_,hf⟩ := hf
    filter_upwards [he,hf] with h hu hh
    obtain ⟨u,he,_,hA,hB⟩ := hu
    have hc := elliptic_sup u he hA hB
    refine ⟨memLp_top_of_bound hh.1.1 _ hc,?_⟩
    rw [eLpNorm_exponent_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound hc)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hs (by positivity)))
  · intro i
    refine ⟨√(A * Sobolev.S₃),Real.sqrt_nonneg _,?_⟩
    filter_upwards [he] with h hu
    obtain ⟨u,_,he,hA,hB⟩ := hu
    exact elliptic_three u i (he i) hA hB

end Curvature.RicciCoordinates.Difference
