import Curvature.Optical.Massive.Blocks.Parts
import Curvature.Optical.Massive.Rows.Second
import Curvature.Optical.MassiveShear.Transverse.Bounds

/-!
# Integration by parts on a cut

For `st:fd116-2:transverse`. The differential of a scalar `s`, paired with the covector part of a
compact smooth section, is moved to the covariant divergence of the section. So the pairing costs
`‖s‖₂` and the norm of the gradient of the section. A coefficient times a section has the
supremum and the differential in `L²` that are needed for the pairing of order `-1/2`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical.MassiveShear.Transverse

open Massive (W₂ Covector stf Plane Small block₂ spin S₂_first S₂_second pair₂_entries)
open Sharp (X)

attribute [local instance] InnerProductSpace.complexToReal

/-- The element of the second block with a real covector part. -/
def covec (a : Fin 2 → ℝ) : W₂ := WithLp.toLp 2 (0,WithLp.toLp 2 fun i => (a i : ℂ))

theorem covec_snd (a : Fin 2 → ℝ) (i : Fin 2) : (covec a).ofLp.2 i = (a i : ℂ) := rfl

theorem covec_fst (a : Fin 2 → ℝ) (i j : Fin 2) : (covec a).ofLp.1.val ![i,j] = 0 := rfl

theorem covec_inner (a : Fin 2 → ℝ) (u : W₂) :
    ⟪covec a,u⟫_ℂ = ∑ i, (a i : ℂ) * u.ofLp.2 i := by
  rw [pair₂_entries,Fin.sum_univ_two,covec_fst,covec_fst,covec_snd,covec_snd,Complex.conj_ofReal,
    Complex.conj_ofReal,map_zero]
  ring

theorem covec_norm (a : Fin 2 → ℝ) : ‖covec a‖ ≤ ∑ i, |a i| := by
  have h₀ : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_of_sq_le_sq ?_ h₀
  have h₁ : ((‖covec a‖ ^ 2 : ℝ) : ℂ) = ((∑ i, a i ^ 2 : ℝ) : ℂ) := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (covec a)
    rw [covec_inner] at h
    push_cast
    rw [← Complex.coe_algebraMap] at *
    refine (h.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [covec_snd,sq]
    rfl
  rw [Complex.ofReal_inj.mp h₁]
  simp only [Fin.sum_univ_two]
  nlinarith [abs_nonneg (a 0),abs_nonneg (a 1),sq_abs (a 0),sq_abs (a 1)]

/-- The component of the covector part. -/
def part (a : Fin 2) : W₂ →L[ℂ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℂ) a).comp (WithLp.sndL 2 ℂ (stf ℂ) Covector)

theorem part_apply (a : Fin 2) (u : W₂) : part a u = u.ofLp.2 a := rfl

theorem part_le (a : Fin 2) (u : W₂) : ‖u.ofLp.2 a‖ ≤ ‖u‖ := by
  refine (PiLp.norm_apply_le u.ofLp.2 a).trans (le_of_sq_le_sq ?_ (norm_nonneg u))
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem area_integral (L : Plane) (f : X → ℂ) :
    ∫ y, f y ∂L.area = ∫ y, (L.J y : ℂ) * f y := by
  change ∫ y, f y ∂(volume : Measure X).withDensity (fun x => ENNReal.ofReal (L.J x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    L.density_smooth.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (L.density_pos y).le,Complex.real_smul]

theorem divergence_spin (L : Plane) (y : X) :
    L.metric.divergence (L.field 0) y = spin L y 1 ∧
      L.metric.divergence (L.field 1) y = -spin L y 0 := by
  have h (v : X) (i : Fin 2) : L.omega y v i i = 0 := by linarith [L.omega_skew y v i i]
  constructor
  · rw [L.field_divergence,Fin.sum_univ_two,h,zero_add]
    rfl
  · rw [L.field_divergence,Fin.sum_univ_two,h,add_zero,L.omega_skew]
    rfl

/-- The differential of a scalar against the covector part of a section. -/
theorem divergence_parts (L : Plane) {s : X → ℝ} (hs : ContDiff ℝ ∞ s) {φ : X → W₂}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ y, ∑ a, (fderiv ℝ s y (L.e y a) : ℂ) * (φ y).ofLp.2 a ∂L.area =
      -∫ y, (s y : ℂ) * ∑ a, (block₂.grad L φ y a).ofLp.2 a ∂L.area := by
  let ψ (a : Fin 2) (y : X) : ℂ := (φ y).ofLp.2 a
  let Q (a : Fin 2) : W₂ →L[ℝ] ℂ := (part a).restrictScalars ℝ
  have eψ (a : Fin 2) : ψ a = Q a ∘ φ := rfl
  have hψ (a : Fin 2) : ContDiff ℝ ∞ (ψ a) := by
    rw [eψ]
    exact (Q a).contDiff.comp hφ
  have dψ (a : Fin 2) (y v : X) : fderiv ℝ (ψ a) y v = (fderiv ℝ φ y v).ofLp.2 a := by
    rw [eψ,((Q a).hasFDerivAt.comp y (hφ.differentiable (by simp) y).hasFDerivAt).fderiv]
    rfl
  have hS : ContDiff ℝ ∞ fun y => (s y : ℂ) := Complex.ofRealCLM.contDiff.comp hs
  have dS (y v : X) : fderiv ℝ (fun y => (s y : ℂ)) y v = (fderiv ℝ s y v : ℂ) :=
    DFunLike.congr_fun ((Complex.ofRealCLM.hasFDerivAt.comp y
      (hs.differentiable (by simp) y).hasFDerivAt).fderiv) v
  have zφ {y : X} (hy : y ∉ tsupport φ) (a : Fin 2) : ψ a y = 0 := by
    change (φ y).ofLp.2 a = 0
    rw [image_eq_zero_of_notMem_tsupport hy]
    rfl
  have cψ (a : Fin 2) : HasCompactSupport (ψ a) := .intro hc fun y hy => zφ hy a
  let u (a : Fin 2) (y : X) : ℂ := s y * ψ a y
  have hu (a : Fin 2) : ContDiff ℝ ∞ (u a) := hS.mul (hψ a)
  have cu (a : Fin 2) : HasCompactSupport (u a) := (cψ a).mul_left
  have du (a : Fin 2) (y v : X) : fderiv ℝ (u a) y v =
      (fderiv ℝ s y v : ℂ) * ψ a y + s y * (fderiv ℝ φ y v).ofLp.2 a := by
    have h := (hS.differentiable (by simp) y).hasFDerivAt.mul
      ((hψ a).differentiable (by simp) y).hasFDerivAt
    refine (DFunLike.congr_fun h.fderiv v).trans ?_
    rw [add_apply,smul_apply,smul_apply,dψ,dS,smul_eq_mul,smul_eq_mul]
    ring
  have i₁ (a : Fin 2) : Integrable (fun y => fderiv ℝ (u a) y (L.e y a)) L.area :=
    (((hu a).fderiv_right (m := ∞) (by simp)).clm_apply (L.regular a)).continuous
      |>.integrable_of_hasCompactSupport (.intro (cu a) fun y hy => by
        rw [fderiv_of_notMem_tsupport ℝ hy,zero_apply])
  have i₂ (a : Fin 2) : Integrable (fun y => L.metric.divergence (L.field a) y • u a y)
      L.area := by
    have h : Continuous fun y => L.metric.divergence (L.field a) y := by
      obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · simp only [(divergence_spin L _).1]
        exact (Massive.spin_smooth L 1).continuous
      · simp only [(divergence_spin L _).2]
        exact (Massive.spin_smooth L 0).continuous.neg
    exact (h.smul (hu a).continuous).integrable_of_hasCompactSupport (cu a).smul_left
  let A (y : X) : ℂ := ∑ a, (fderiv ℝ s y (L.e y a) : ℂ) * (φ y).ofLp.2 a
  let B (y : X) : ℂ := (s y : ℂ) * ∑ a, (block₂.grad L φ y a).ofLp.2 a
  have hG (a : Fin 2) : Continuous fun y => (block₂.grad L φ y a).ofLp.2 a :=
    ((part a).continuous.comp ((PiLp.continuous_apply 2 _ a).comp
      (block₂.grad_smooth L hφ).continuous))
  have iA : Integrable A L.area := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.intro hc fun y hy => ?_)
    · exact continuous_finsetSum _ fun a _ => (Complex.continuous_ofReal.comp
        ((hs.fderiv_right (m := ∞) (by simp)).clm_apply (L.regular a)).continuous).mul
          (hψ a).continuous
    · exact Finset.sum_eq_zero fun a _ => by
        rw [show (φ y).ofLp.2 a = 0 from zφ hy a,mul_zero]
  have iB : Integrable B L.area := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.intro hc fun y hy => ?_)
    · exact hS.continuous.mul (continuous_finsetSum _ fun a _ => hG a)
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
      rw [block₂.grad_entry_zero L hy a]
      rfl
  have key (y : X) : A y + B y =
      (fderiv ℝ (u 0) y (L.e y 0) + L.metric.divergence (L.field 0) y • u 0 y) +
        (fderiv ℝ (u 1) y (L.e y 1) + L.metric.divergence (L.field 1) y • u 1 y) := by
    have hg (a : Fin 2) : (block₂.grad L φ y a).ofLp.2 a =
        (fderiv ℝ φ y (L.e y a)).ofLp.2 a + (spin L y a : ℂ) * (block₂.S (φ y)).ofLp.2 a := by
      rw [block₂.grad_apply]
      rfl
    simp only [A,B,Fin.sum_univ_two,hg,S₂_first,S₂_second,du,(divergence_spin L y).1,
      (divergence_spin L y).2,Complex.real_smul,u,ψ]
    push_cast
    ring
  have e₀ (a : Fin 2) : ∫ y, (fderiv ℝ (u a) y (L.e y a) +
      L.metric.divergence (L.field a) y • u a y) ∂L.area = 0 :=
    (integral_add (i₁ a) (i₂ a)).trans ((congrArg (· + ∫ y, L.metric.divergence (L.field a) y •
      u a y ∂L.area) (L.scalar_parts (hu a) (cu a) a)).trans (neg_add_cancel _))
  have h₁ : (∫ y, A y ∂L.area) + ∫ y, B y ∂L.area = 0 :=
    (integral_add iA iB).symm.trans ((integral_congr_ae (.of_forall key)).trans
      ((integral_add ((i₁ 0).add (i₂ 0)) ((i₁ 1).add (i₂ 1))).trans
        ((congrArg₂ (· + ·) (e₀ 0) (e₀ 1)).trans (add_zero 0))))
  exact eq_neg_of_add_eq_zero_left h₁

/-- A product of two factors in `L²` has a bounded integral. -/
theorem pair_integral {H : X → ℂ} {f g : X → ℝ} {F₁ F₂ : ℝ} (hf : Sized 2 f F₁)
    (hg : Sized 2 g F₂) (h : ∀ y, ‖H y‖ ≤ ‖f y * g y‖) : ‖∫ y, H y‖ ≤ F₁ * F₂ := by
  letI : ENNReal.HolderTriple 2 2 1 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have h₅ : eLpNorm (fun y => f y * g y) 1 volume ≤ ENNReal.ofReal (F₁*F₂) := by
    rw [ENNReal.ofReal_mul hf.nonneg]
    exact (eLpNorm_smul_le_mul_eLpNorm hg.continuous.aestronglyMeasurable
      hf.continuous.aestronglyMeasurable).trans (mul_le_mul' hf.bound hg.bound)
  have h₆ : ‖∫ y, H y‖ₑ ≤ ENNReal.ofReal (F₁*F₂) := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ h₅)
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact lintegral_mono fun y => enorm_le_iff_norm_le.mpr (h y)
  rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (mul_nonneg hf.nonneg hg.nonneg)] at h₆

/-- The size of a section and of its gradient, as functions on the chart. -/
theorem Order.sized {L : Plane} {w : X → W₂} {B : ℝ} (h : Order block₂ L w B) (hB : 0 ≤ B) :
    Sized 2 (fun y => ‖w y‖) B ∧ Sized 4 (fun y => ‖w y‖) B ∧
      Sized 2 (fun y => ‖block₂.grad L w y‖) B :=
  ⟨⟨h.smooth.continuous.norm,hB,(eLpNorm_norm w).trans_le h.two⟩,
    ⟨h.smooth.continuous.norm,hB,(eLpNorm_norm w).trans_le h.four⟩,
    ⟨(block₂.grad_smooth L h.smooth).continuous.norm,hB,(eLpNorm_norm _).trans_le h.grad⟩⟩

/-- The pairing of the differential of a scalar with the covector part of a test. -/
theorem source_parts {C₀ h η : ℝ} (P : Small C₀ h η) {s : X → ℝ} (hs : ContDiff ℝ ∞ s)
    {φ : X → W₂} {A B : ℝ} (e : Sized 2 s A) (hc : HasCompactSupport φ) (hB : 0 ≤ B)
    (hφ : Order block₂ P.toPlane φ B) :
    ‖∫ y, ∑ a, (fderiv ℝ s y (P.e y a) : ℂ) * (φ y).ofLp.2 a ∂P.area‖ ≤ 4*(A*B) := by
  have h₁ := divergence_parts P.toPlane hs hφ.smooth hc
  rw [h₁,norm_neg,area_integral]
  have h₂ := e.of_le (c := 4) (by norm_num) (g := fun y => 4 * s y)
    (continuous_const.mul e.continuous) fun y => by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine (pair_integral h₂ (hφ.sized hB).2.2 fun y => ?_).trans_eq (by ring)
  have h₃ (a : Fin 2) : ‖(block₂.grad P.toPlane φ y a).ofLp.2 a‖ ≤ ‖block₂.grad P.toPlane φ y‖ :=
    (part_le a _).trans (PiLp.norm_apply_le _ a)
  have h₄ : ‖∑ a, (block₂.grad P.toPlane φ y a).ofLp.2 a‖ ≤ 2 * ‖block₂.grad P.toPlane φ y‖ := by
    rw [Fin.sum_univ_two,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₃ 0) (h₃ 1))
  have h₅ : ‖(P.J y : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (P.J_pos y).le]
    exact (P.J_range y).2
  have h₆ : ‖(s y : ℂ)‖ = ‖s y‖ := Complex.norm_real _
  have h₇ : ‖4 * s y * ‖block₂.grad P.toPlane φ y‖‖ =
      2 * (‖s y‖ * (2 * ‖block₂.grad P.toPlane φ y‖)) := by
    rw [norm_mul,norm_norm,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    ring
  rw [h₇,norm_mul,norm_mul,h₆]
  exact mul_le_mul h₅ (mul_le_mul_of_nonneg_left h₄ (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_two

/-- A real coefficient times the image of a section under a fixed map. -/
theorem coefficient_section {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {c : X → ℝ} {w : X → W} (R : W →L[ℝ] V)
    {A₀ A₁ B₀ B₁ : ℝ} (hc : ContDiff ℝ ∞ c) (hw : ContDiff ℝ ∞ w) (h₀ : ∀ y, |c y| ≤ A₀)
    (h₁ : eLpNorm (fderiv ℝ c) 2 volume ≤ ENNReal.ofReal A₁) (hA : 0 ≤ A₁)
    (k₀ : ∀ y, ‖w y‖ ≤ B₀) (k₁ : eLpNorm (fderiv ℝ w) 2 volume ≤ ENNReal.ofReal B₁)
    (hB : 0 ≤ B₁) : ContDiff ℝ ∞ (fun y => c y • R (w y)) ∧
      (∀ y, ‖c y • R (w y)‖ ≤ ‖R‖*(A₀*B₀)) ∧
        eLpNorm (fderiv ℝ fun y => c y • R (w y)) 2 volume ≤
          ENNReal.ofReal (‖R‖*(A₀*B₁ + A₁*B₀)) := by
  have hA₀ : 0 ≤ A₀ := (abs_nonneg _).trans (h₀ 0)
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans (k₀ 0)
  have hR := norm_nonneg R
  refine ⟨hc.smul (R.contDiff.comp hw),fun y => ?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul (h₀ y) ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (k₀ y) hR))
      (norm_nonneg _) hA₀).trans_eq (by ring)
  · have hd (y : X) : ‖fderiv ℝ (fun y => c y • R (w y)) y‖ ≤
        ‖‖R‖*A₀ * ‖fderiv ℝ w y‖ + ‖R‖*B₀ * ‖fderiv ℝ c y‖‖ := by
      have h := (hc.differentiable (by simp) y).hasFDerivAt.smul
        (R.hasFDerivAt.comp y (hw.differentiable (by simp) y).hasFDerivAt)
      have e : fderiv ℝ (fun y => c y • R (w y)) y = c y • R.comp (fderiv ℝ w y) +
          (fderiv ℝ c y).smulRight (R (w y)) := h.fderiv
      rw [e,Real.norm_of_nonneg (by positivity)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,Real.norm_eq_abs]
        refine (mul_le_mul (h₀ y) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          hA₀).trans_eq (by ring)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        refine (mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (k₀ y) hR)) (norm_nonneg _)).trans_eq (by ring)
    have m₁ : Continuous fun y => ‖R‖*A₀ * ‖fderiv ℝ w y‖ :=
      continuous_const.mul (hw.continuous_fderiv (by simp)).norm
    have m₂ : Continuous fun y => ‖R‖*B₀ * ‖fderiv ℝ c y‖ :=
      continuous_const.mul (hc.continuous_fderiv (by simp)).norm
    refine (eLpNorm_mono hd).trans ((eLpNorm_add_le m₁.aestronglyMeasurable
      m₂.aestronglyMeasurable one_le_two).trans ?_)
    have e₁ : eLpNorm (fun y => ‖R‖*A₀ * ‖fderiv ℝ w y‖) 2 volume ≤
        ENNReal.ofReal (‖R‖*A₀) * ENNReal.ofReal B₁ :=
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fderiv ℝ w) (.of_forall fun y => by
        rw [Real.norm_of_nonneg (by positivity)]) 2).trans (mul_le_mul' le_rfl k₁)
    have e₂ : eLpNorm (fun y => ‖R‖*B₀ * ‖fderiv ℝ c y‖) 2 volume ≤
        ENNReal.ofReal (‖R‖*B₀) * ENNReal.ofReal A₁ :=
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fderiv ℝ c) (.of_forall fun y => by
        rw [Real.norm_of_nonneg (by positivity)]) 2).trans (mul_le_mul' le_rfl h₁)
    refine (add_le_add e₁ e₂).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end Curvature.Optical.MassiveShear.Transverse
