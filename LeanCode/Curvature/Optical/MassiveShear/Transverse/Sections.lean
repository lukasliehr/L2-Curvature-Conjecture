import Curvature.Optical.MassiveShear.SliceGradient
import Curvature.Optical.MassiveShear.Transverse.Duality
import Curvature.Sharp.PlaneAction

/-!
# Section norms at order one in the chart

For `st:fd116-2:transverse`. The graph norm of a section on a cut bounds its norms in `L²` and `L⁴`
for `dy`, the norms of its differential and covariant gradient and the `H^{1/2}` norms of the
components of a test. The pairing of a real coefficient of order `-1/2` with the product of two
sections then has the product of the three norms as a bound.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Optical.MassiveShear.Transverse

open CutTrace (Weak Coefficient multiplierCost)
open Massive (Small Area)
open Massive.Graph (Models read graphCost graphCost_one Conclusion)
open Sharp (X coordinateH)
open Sobolev (L2Class Hs Gradient HasWeakGradient axis classicalGradient)
open Sobolev.VectorDistribution (Test schwartz)

attribute [local instance] InnerProductSpace.complexToReal

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The operator norm of a differential is at most the length of the gradient. -/
theorem fderiv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : X → V) (y : X) :
    ‖fderiv ℝ f y‖ ≤ ‖classicalGradient f y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hv : fderiv ℝ f y v = ∑ j, v j • fderiv ℝ f y (axis j) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    simp only [map_sum,map_smul]
  rw [hv,PiLp.norm_eq_of_L2,EuclideanSpace.norm_eq,mul_comm]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A product of factors in `L⁴`, `L²` and `L⁴` has a bounded integral. -/
theorem triple_integral {H : X → ℂ} {f g k : X → ℝ} {F₁ F₂ F₃ : ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hk : AEStronglyMeasurable k volume) (h₁ : 0 ≤ F₁) (h₂ : 0 ≤ F₂) (h₃ : 0 ≤ F₃)
    (e₁ : eLpNorm f 4 volume ≤ ENNReal.ofReal F₁) (e₂ : eLpNorm g 2 volume ≤ ENNReal.ofReal F₂)
    (e₃ : eLpNorm k 4 volume ≤ ENNReal.ofReal F₃) (h : ∀ y, ‖H y‖ ≤ ‖f y * k y * g y‖) :
    ‖∫ y, H y‖ ≤ F₁ * F₂ * F₃ := by
  have h₄ := CutTrace.product_L2 hf hk h₁ e₁ e₃
  letI : ENNReal.HolderTriple 2 2 1 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have h₅ : eLpNorm (fun y => f y * k y * g y) 1 volume ≤ ENNReal.ofReal (F₁*F₃*F₂) := by
    rw [ENNReal.ofReal_mul (mul_nonneg h₁ h₃)]
    exact (eLpNorm_smul_le_mul_eLpNorm hg (hf.mul hk)).trans (mul_le_mul' h₄ e₂)
  have h₆ : ‖∫ y, H y‖ₑ ≤ ENNReal.ofReal (F₁*F₃*F₂) := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ h₅)
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact lintegral_mono fun y => enorm_le_iff_norm_le.mpr (h y)
  rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₆
  exact h₆.trans_eq (by ring)

/-- The norms at order one of a smooth section in the chart. -/
structure Order (D : Massive.Block W) (P : Massive.Plane) (w : X → W) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  two : eLpNorm w 2 volume ≤ ENNReal.ofReal B
  four : eLpNorm w 4 volume ≤ ENNReal.ofReal B
  deriv : eLpNorm (fderiv ℝ w) 2 volume ≤ ENNReal.ofReal B
  grad : eLpNorm (D.grad P w) 2 volume ≤ ENNReal.ofReal B

/-- The constant of the section norms. -/
def orderCost (D : Massive.Block W) (C : ℝ) : ℝ :=
  graphCost C * (Sharp.PlaneSobolev.C (1/2) + 1) * (4 + 2 * ‖D.S‖)

theorem orderCost_pos (D : Massive.Block W) (C : ℝ) : 0 < orderCost D C := by
  have h₁ : 0 < graphCost C := zero_lt_one.trans_le graphCost_one
  have h₂ := Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range
  unfold orderCost
  positivity

variable {C₀ h η C : ℝ} {D : Massive.Block W} {P : Small C₀ h η}

/-- The covariant gradient of a smooth section in terms of its differential. -/
theorem grad_le (w : X → W) (y : X) : ‖D.grad P.toPlane w y‖ ≤
    4 * ‖fderiv ℝ w y‖ + ∑ i, ‖D.S‖ * (‖Massive.spin P.toPlane y i‖ * ‖w y‖) := by
  have h₁ (i : Fin 2) : ‖D.grad P.toPlane w y i‖ ≤
      2 * ‖fderiv ℝ w y‖ + ‖D.S‖ * (‖Massive.spin P.toPlane y i‖ * ‖w y‖) := by
    have h₂ : ‖P.e y i‖ ≤ 2 := by
      refine le_of_sq_le_sq ((P.frame_column y i).trans (by norm_num)) two_pos.le
    rw [D.grad_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((fderiv ℝ w y).le_opNorm _).trans ((mul_le_mul_of_nonneg_left h₂
        (norm_nonneg _)).trans_eq (mul_comm _ _))
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (D.S.le_opNorm _) (norm_nonneg _)).trans_eq
        (mul_left_comm _ _ _)
  have h₂ : ‖D.grad P.toPlane w y‖ ≤ ∑ i, ‖D.grad P.toPlane w y i‖ := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [Sobolev.gradient_norm_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  refine h₂.trans ((Finset.sum_le_sum fun i _ => h₁ i).trans_eq ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  ring

variable [FiniteDimensional ℂ W] [CompleteSpace W] {M : Models D P C} {hd : D.Clifford}

/-- The norms of a smooth section which represents an element of the graph space. -/
theorem Order.of_graph (hM : Conclusion M hd) {w : X → W} (hw : ContDiff ℝ ∞ w)
    {u : D.gradGraph P.toPlane} (hu : ⇑(D.include₁ P.toPlane u) =ᵐ[P.area] w) :
    Order D P.toPlane w (orderCost D C * ‖u‖) := by
  have hC := Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range
  set A : ℝ := graphCost C * (Sharp.PlaneSobolev.C (1/2) + 1) * ‖u‖ with hA
  have hS := norm_nonneg D.S
  have hG : 0 ≤ graphCost C := zero_le_one.trans graphCost_one
  have hA₀ : 0 ≤ A := by positivity
  let f := M.lift hd u
  have hf : ‖f‖ ≤ graphCost C * ‖u‖ := (hM.one u).2.1
  have hf₁ : ‖f‖ ≤ A := hf.trans (by
    rw [hA]
    nlinarith [mul_nonneg hG (norm_nonneg u)])
  have he : ⇑(Hs.physical zero_le_one f) =ᵐ[volume] w := by
    rw [(hM.one u).1]
    exact (Massive.Graph.read_ae P _).trans (P.plane.ae_iff.mp hu)
  have h₂ : eLpNorm w 2 volume ≤ ENNReal.ofReal A := by
    rw [← eLpNorm_congr_ae he,← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((Hs.physical_norm_le _ _).trans hf₁)
  have h₄ : eLpNorm w 4 volume ≤ ENNReal.ofReal A := by
    have h := Massive.Graph.Perturbation.four (by norm_num : (1/2:ℝ) ≤ 1) f
    rw [eLpNorm_congr_ae he,← ofReal_norm,← ENNReal.ofReal_mul hC.le] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hA]
    nlinarith [mul_le_mul_of_nonneg_left hf hC.le,mul_nonneg hG (norm_nonneg u)]
  have h₁ : eLpNorm (fderiv ℝ w) 2 volume ≤ ENNReal.ofReal A := by
    obtain ⟨g,hg⟩ := Hs.exists_gradient f
    have hc : HasWeakGradient ⊤ w (classicalGradient w) :=
      ⟨hw.continuous.locallyIntegrable.locallyIntegrableOn _,fun j =>
        Sobolev.hasWeakDeriv_of_contDiffOn (hw.of_le (by simp)).contDiffOn _⟩
    have hg' : HasWeakGradient ⊤ w g := by
      refine ⟨hc.1,fun j => (hg.2 j).congr ?_ .rfl⟩
      exact ae_restrict_of_ae he
    have hu' := hg'.unique hc
    rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hu'
    have hn : ‖g‖ ≤ ‖f‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg f)
      rw [Hs.norm_one_sq hg]
      exact le_add_of_nonneg_left (sq_nonneg _)
    refine (eLpNorm_mono (fderiv_le w)).trans ?_
    rw [← eLpNorm_congr_ae hu',← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hn.trans hf₁)
  have hs (i : Fin 2) : eLpNorm (fun y => Massive.spin P.toPlane y i) 4 volume ≤
      ENNReal.ofReal 1 :=
    (Massive.Graph.Perturbation.spin_bound P i).trans
      (ENNReal.ofReal_le_ofReal (by linarith [P.small_le]))
  have hm : A ≤ orderCost D C * ‖u‖ := by
    rw [orderCost,mul_right_comm,← hA]
    nlinarith
  have h₃ : eLpNorm (D.grad P.toPlane w) 2 volume ≤ ENNReal.ofReal (orderCost D C * ‖u‖) := by
    have m₁ : AEStronglyMeasurable (fun y => 4 * ‖fderiv ℝ w y‖) volume :=
      (continuous_const.mul (hw.continuous_fderiv (by simp)).norm).aestronglyMeasurable
    have c₂ (i : Fin 2) : Continuous fun y => ‖Massive.spin P.toPlane y i‖ :=
      (Massive.spin_smooth P.toPlane.coordinates i).continuous.norm
    have m₂ (i : Fin 2) : AEStronglyMeasurable
        (fun y => ‖D.S‖ * (‖Massive.spin P.toPlane y i‖ * ‖w y‖)) volume :=
      (continuous_const.mul ((c₂ i).mul hw.continuous.norm)).aestronglyMeasurable
    have e₁ : eLpNorm (fun y => 4 * ‖fderiv ℝ w y‖) 2 volume ≤ ENNReal.ofReal (4*A) := by
      refine (eLpNorm_const_smul_le (c := (4:ℝ)) (f := fun y => ‖fderiv ℝ w y‖)).trans ?_
      rw [eLpNorm_norm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
        Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      exact mul_le_mul_right h₁ _
    have e₂ (i : Fin 2) : eLpNorm (fun y => ‖D.S‖ * (‖Massive.spin P.toPlane y i‖ * ‖w y‖)) 2
        volume ≤ ENNReal.ofReal (‖D.S‖ * A) := by
      refine (eLpNorm_const_smul_le (c := ‖D.S‖)
        (f := fun y => ‖Massive.spin P.toPlane y i‖ * ‖w y‖)).trans ?_
      rw [ENNReal.ofReal_mul hS,Real.enorm_of_nonneg hS]
      refine mul_le_mul_right ?_ _
      have h := CutTrace.product_L2 (B := 1) (D := A) (c₂ i).aestronglyMeasurable
        hw.continuous.norm.aestronglyMeasurable zero_le_one ((eLpNorm_norm _).trans_le (hs i))
        ((eLpNorm_norm _).trans_le h₄)
      rwa [one_mul] at h
    refine (eLpNorm_mono_real (grad_le w)).trans ?_
    refine (eLpNorm_add_le m₁ (Finset.aestronglyMeasurable_fun_sum _ fun i _ => m₂ i)
      one_le_two).trans ?_
    have e₃ : eLpNorm (fun y => ∑ i, ‖D.S‖ * (‖Massive.spin P.toPlane y i‖ * ‖w y‖)) 2 volume ≤
        ∑ _i : Fin 2, ENNReal.ofReal (‖D.S‖ * A) := by
      have h := eLpNorm_sum_le (s := Finset.univ) (fun i _ => m₂ i) (one_le_two (α := ℝ≥0∞))
      rw [Finset.sum_fn] at h
      exact h.trans (Finset.sum_le_sum fun i _ => e₂ i)
    refine (add_le_add e₁ e₃).trans_eq ?_
    rw [Fin.sum_univ_two,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),orderCost,mul_right_comm,← hA]
    congr 1
    ring
  exact ⟨hw,h₂.trans (ENNReal.ofReal_le_ofReal hm),h₄.trans (ENNReal.ofReal_le_ofReal hm),
    h₁.trans (ENNReal.ofReal_le_ofReal hm),h₃⟩

/-- The components of a test are scalar tests, with the graph norm as a bound at order `1/2`. -/
theorem Tests.component (hM : Conclusion M hd) {φ : X → W} {u : D.gradGraph P.toPlane}
    (hφ : Tests D P.toPlane φ u) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ W) (i : ι) :
    ∃ ψ : Test 2 ℂ, (∀ y, ψ y = b.repr (φ y) i) ∧
      ‖Hs.ofSchwartz (1/2) (schwartz ψ)‖ ≤ graphCost C * ‖u‖ := by
  let L := Sharp.coord b i
  let Φ : 𝓢(X,W) := hφ.compact.toSchwartzMap hφ.smooth
  let ψ : Test 2 ℂ := ⟨fun y => L (φ y),L.contDiff.restrict_scalars ℝ |>.comp hφ.smooth,
    hφ.compact.comp_left (map_zero L),subset_univ _⟩
  refine ⟨ψ,fun y => rfl,?_⟩
  have hi : (1/2:ℝ) ≤ 1 := by norm_num
  have h₁ : schwartz ψ = SchwartzMap.postcompCLM L Φ := by
    ext y
    rfl
  have h₂ : M.lift hd u = Hs.ofSchwartz 1 Φ := by
    refine Hs.physical_injective zero_le_one (Lp.ext ?_)
    rw [(hM.one u).1]
    refine ((Massive.Graph.read_ae P _).trans (P.plane.ae_iff.mp hφ.value)).trans ?_
    rw [Hs.physical_ofSchwartz]
    exact (SchwartzMap.coeFn_toLp Φ 2 volume).symm
  rw [h₁,← Sharp.coordinateH_schwartz,← Hs.lower_ofSchwartz hi,← h₂]
  exact (Sharp.coordinateH_norm b i _).trans ((Hs.norm_lower_le hi _).trans (hM.one u).2.1)

omit [FiniteDimensional ℂ W] [CompleteSpace W] in
/-- The pairing of a coefficient at order `-1/2` with the product of two sections. -/
theorem pairing_weak {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ W) {r : X → ℝ}
    {B A N : ℝ} (hr : Weak (-(1/2)) r B) {a φ : X → W} (ha : ContDiff ℝ ∞ a)
    (hA : ∀ y, ‖a y‖ ≤ A) (hd : eLpNorm (fderiv ℝ a) 2 volume ≤ ENNReal.ofReal A)
    (hφ : ∀ i, ∃ ψ : Test 2 ℂ, (∀ y, ψ y = b.repr (φ y) i) ∧
      ‖Hs.ofSchwartz (1/2) (schwartz ψ)‖ ≤ N) :
    ‖∫ y, (r y : ℂ) * ⟪a y,φ y⟫_ℂ‖ ≤ Fintype.card ι * (2 * (multiplierCost A * B * N)) := by
  choose ψ hψ hN using hφ
  let L (i : ι) : W →L[ℝ] ℂ := (Sharp.coord b i).restrictScalars ℝ
  have hL (i : ι) (z : W) : ‖L i z‖ ≤ ‖z‖ :=
    (PiLp.norm_apply_le (b.repr z) i).trans_eq (b.repr.norm_map z)
  have hc (T : ℂ →L[ℝ] ℝ) (hT : ∀ z, |T z| ≤ ‖z‖) (i : ι) :
      Coefficient (fun y => T (L i (a y))) A := by
    refine ⟨(T.comp (L i)).contDiff.comp ha,fun y => (hT _).trans ((hL i _).trans (hA y)),?_⟩
    refine (eLpNorm_mono fun y => ?_).trans hd
    have h : fderiv ℝ (fun y => T (L i (a y))) y = (T.comp (L i)).comp (fderiv ℝ a y) :=
      ((T.comp (L i)).hasFDerivAt.comp y (ha.differentiable (by simp) y).hasFDerivAt).fderiv
    rw [h]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
      ((hT _).trans (hL i z)).trans_eq (one_mul _).symm
  have h₁ (i : ι) := hr.coeff (hc Complex.reCLM (fun z => Complex.abs_re_le_norm z) i) (.inr rfl)
  have h₂ (i : ι) := hr.coeff (hc Complex.imCLM (fun z => Complex.abs_im_le_norm z) i) (.inr rfl)
  have hB : 0 ≤ multiplierCost A * B := mul_nonneg
    (CutTrace.multiplierCost_nonneg ((norm_nonneg _).trans (hA 0))) hr.nonneg
  have key (y : X) : (r y : ℂ) * ⟪a y,φ y⟫_ℂ = ∑ i,
      (ψ i y * ((Complex.reCLM (L i (a y)) * r y : ℝ) : ℂ) -
        Complex.I * (ψ i y * ((Complex.imCLM (L i (a y)) * r y : ℝ) : ℂ))) := by
    have h : ⟪a y,φ y⟫_ℂ = ∑ i, conj (L i (a y)) * ψ i y := by
      rw [← b.repr.inner_map_map,PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hψ,RCLike.inner_apply,mul_comm]
      rfl
    rw [h,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz : conj (L i (a y)) =
        (Complex.reCLM (L i (a y)) : ℂ) - Complex.I * (Complex.imCLM (L i (a y)) : ℂ) := by
      refine Complex.ext ?_ ?_ <;> simp
    rw [hz]
    push_cast
    ring
  simp only [key]
  have i₁ (i : ι) := CutTrace.integrable_test (h₁ i).continuous (ψ i)
  have i₂ (i : ι) := CutTrace.integrable_test (h₂ i).continuous (ψ i)
  have hs := integral_finsetSum (μ := volume) Finset.univ fun i _ =>
    (i₁ i).sub ((i₂ i).const_mul Complex.I)
  simp only [Pi.sub_apply] at hs
  rw [hs]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul]))
  rw [integral_sub (i₁ i) ((i₂ i).const_mul _),integral_const_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,two_mul]
  have e₁ := (h₁ i).bound (ψ i)
  have e₂ := (h₂ i).bound (ψ i)
  rw [neg_neg] at e₁ e₂
  exact add_le_add (e₁.trans (mul_le_mul_of_nonneg_left (hN i) hB))
    (e₂.trans (mul_le_mul_of_nonneg_left (hN i) hB))

end Curvature.Optical.MassiveShear.Transverse
