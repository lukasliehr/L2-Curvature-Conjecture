import Curvature.Connection.Temporal.Classes
import Curvature.Elliptic.ReferenceChart.Frame
import Curvature.Elliptic.ScalarChart.Coefficients.Frame
import Curvature.Elliptic.ScalarChart.Coefficients.Pointwise
import Curvature.Measure.Mollifier.Product
import Curvature.Sobolev.Homogeneous
import Curvature.Weighted.EllipticNorms.Arrays
import Curvature.Weighted.Products

/-!
# Weak derivatives in a moving spatial frame

Part 7, `st:fd038-2:frame-derivatives`. The weak product rule with the smooth coefficients of the
frame gives `e_i(e_j v) = e_i^b e_j^c D_b D_c v + e_i^b (D_b e_j^c) D_c v`. The two bounds
`|Eᵀ| ≤ √2` and Cauchy's inequality give `|ddv| ≤ 2|D²v| + √2 |De||Dv|` pointwise. For a smooth
function `n ≥ 1/2` the product rule `D(n⁻¹w) = n⁻¹Dw - n⁻²(Dn)w` and the exponents `(3,6,2)` give
the bounds in the homogeneous space.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal

open Elliptic (Form Index Point WeakGradient WeakHessian)
open Elliptic renaming Field → Map, Mat → Mat₃
open Elliptic.ReferenceChart (read d dd Orthonormal Partials)
open Elliptic.ReferenceChart renaming D → Dx
open Mixed (unitIndex)
open Sobolev (Gradient HasWeakDeriv HasWeakGradient HasWeakPartial axis classicalGradient)
open Sobolev.Homogeneous (DotH1)

namespace FrameDerivatives

section Entries

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The embedding of the jth component. -/
def slot (j : Index) : V →L[ℝ] Form V :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Index => V).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Index => V) j

theorem slot_apply (j k : Index) (v : V) : slot j v k = if k = j then v else 0 := by
  change (Pi.single j v : Index → V) k = _
  rw [Pi.single_apply]

theorem sum_slot (u : Form V) : ∑ j, slot j (u j) = u := PiLp.ext fun k => by
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  exact (Finset.sum_congr rfl fun j _ => slot_apply j k (u j)).trans (by simp)

/-- A weak derivative of an array is the array of the weak derivatives. -/
theorem weak_components [CompleteSpace V] {vs : List Point} {F G : Map (Form V)}
    (h : ∀ j, HasWeakDeriv volume ⊤ vs (fun x => F x j) (fun x => G x j)) :
    HasWeakDeriv volume ⊤ vs F G := by
  have hs := Sobolev.HasWeakDeriv.finset_sum Finset.univ fun j _ => (h j).postcomp (slot j)
  have he (u : Map (Form V)) : (fun x => ∑ j, (slot j ∘ fun x => u x j) x) = u :=
    funext fun x => sum_slot (u x)
  rwa [he,he] at hs

/-- The array `(D_b e_j^c) D_c v`. -/
def turned (e : Map Mat₃) (G : Map (Form V)) (x : Point) : Form (Form V) :=
  WithLp.toLp 2 fun b => WithLp.toLp 2 fun j => ∑ c, fderiv ℝ e x (axis b) c j • G x c

/-- The array `e_i^b e_j^c D_b D_c v + e_i^b (D_b e_j^c) D_c v`. -/
def second (e : Map Mat₃) (G : Map (Form V)) (H : Map (Form (Form V))) :
    Map (Form (Form V)) :=
  read e fun x => (WithLp.toLp 2 fun b => read e (fun y => H y b) x) + turned e G x

variable [CompleteSpace V] {e : Map Mat₃} {v : Map V} {G : Map (Form V)}
  {H : Map (Form (Form V))}

/-- The product rule for the frame derivatives. -/
theorem read_weak (he : ContDiff ℝ ∞ e) (h : WeakGradient ⊤ G H) :
    WeakGradient ⊤ (read e G)
      fun x => (WithLp.toLp 2 fun b => read e (fun y => H y b) x) + turned e G x := by
  have hd (b : Index) : HasWeakDeriv volume ⊤ [axis b] (read e G)
      (fun x => read e (fun y => H y b) x + turned e G x b) := by
    refine weak_components fun j => ?_
    have hc (c : Index) : ContDiff ℝ ∞ fun x => e x c j :=
      (RicciCoordinates.coord c j).contDiff.comp he
    have hs := Sobolev.HasWeakDeriv.finset_sum Finset.univ fun c _ =>
      ((h.2 b).postcomp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Index => V) c)).mul_cutoff
        (hc c).contDiffOn
    refine hs.congr (.of_forall fun x => rfl) (.of_forall fun x => ?_)
    change _ = (∑ c, e x c j • H x b c) + ∑ c, fderiv ℝ e x (axis b) c j • G x c
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hq := ((RicciCoordinates.coord c j).hasFDerivAt.comp x
      (he.differentiable (by simp) x).hasFDerivAt).fderiv
    exact congrArg₂ (· + ·) rfl (congrArg (· • G x c) (DFunLike.congr_fun hq (axis b)))
  exact ⟨(hd 0).source,hd⟩

/-- The second frame derivatives of an array with two weak derivatives. -/
theorem dd_eq (he : ContDiff ℝ ∞ e) (h₁ : WeakGradient ⊤ v G) (h₂ : WeakGradient ⊤ G H) :
    dd e v =ᵐ[volume] second e G H := by
  have h := Elliptic.ReferenceChart.d_weak e h₁
  exact Elliptic.ReferenceChart.d_weak e
    (Elliptic.WeakGradient.congr_top (read_weak he h₂) h.symm .rfl)

end Entries

section Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {g e : Map Mat₃}
  (G : Map (Form V)) (H : Map (Form (Form V))) (x : Point)

theorem combination_norm (a : Index → ℝ) (u : Form V) :
    ‖∑ c, a c • u c‖ ^ 2 ≤ (∑ c, a c ^ 2) * ‖u‖ ^ 2 := by
  have h : ‖∑ c, a c • u c‖ ≤ ∑ c, |a c| * ‖u c‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_smul,Real.norm_eq_abs]
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => |a c|) fun c => ‖u c‖
  simp only [sq_abs] at h₂
  rw [PiLp.norm_sq_eq_of_L2]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans h₂

theorem turned_norm : ‖turned e G x‖ ≤ ‖classicalGradient e x‖ * ‖G x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [PiLp.norm_sq_eq_of_L2,show ‖classicalGradient e x b‖ ^ 2 =
    ∑ c, ∑ j, (fderiv ℝ e x (axis b) c j) ^ 2 from frobenius_norm_sq _,Finset.sum_comm,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => combination_norm (fun c => fderiv ℝ e x (axis b) c j) (G x)

/-- The bound `|ddv| ≤ 2|D²v| + √2 |De||Dv|`. -/
theorem second_norm (hg : Elliptic.ScalarChart.Metric g) (he : Orthonormal g e) :
    ‖second e G H x‖ ≤ 2 * ‖H x‖ + √2 * (‖classicalGradient e x‖ * ‖G x‖) := by
  have h₁ := (hg.read_bounds he
    (fun x => (WithLp.toLp 2 fun b => read e (fun y => H y b) x) + turned e G x) x).2
  have h₂ : ‖(WithLp.toLp 2 fun b => read e (fun y => H y b) x : Form (Form V))‖ ≤ √2 * ‖H x‖ :=
    Elliptic.ScalarChart.gradient_le (Real.sqrt_nonneg 2) fun b =>
      (hg.read_bounds he (fun y => H y b) x).2
  have h₃ := turned_norm (e := e) G x
  have h₄ : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  calc ‖second e G H x‖ ≤ √2 * (√2 * ‖H x‖ + ‖classicalGradient e x‖ * ‖G x‖) :=
        h₁.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₂ h₃))
          (Real.sqrt_nonneg 2))
    _ = _ := by rw [mul_add,← mul_assoc,h₄]

end Pointwise

section Measurable

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure Point}

theorem components_measurable {F : Map (Form V)}
    (h : ∀ j, AEStronglyMeasurable (fun x => F x j) μ) : AEStronglyMeasurable F μ := by
  have hs : AEStronglyMeasurable (fun x => ∑ j, slot j (F x j)) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
      (slot j).continuous.comp_aestronglyMeasurable (h j)
  simpa only [sum_slot] using hs

theorem read_measurable {e : Map Mat₃} (he : Continuous e) {F : Map (Form V)}
    (h : ∀ j, AEStronglyMeasurable (fun x => F x j) μ) : AEStronglyMeasurable (read e F) μ :=
  components_measurable fun j => Finset.aestronglyMeasurable_fun_sum Finset.univ fun c _ =>
    ((RicciCoordinates.coord c j).continuous.comp he).aestronglyMeasurable.smul (h c)

end Measurable

section Partials

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {v : Map V}

omit [CompleteSpace V] in
theorem partials_gradient (hv : Partials 2 v) : WeakGradient ⊤ v (Weighted.gradient ⊤ v) := by
  have h (i : Index) : HasWeakDeriv volume ⊤ [axis i] v (fun x => Weighted.gradient ⊤ v x i) := by
    have h := hv.weak ⟨unitIndex i,Weighted.mem_indices.mpr (by simp)⟩
    rwa [HasWeakPartial,Weighted.coordinateDirections_unit] at h
  exact ⟨(h 0).source,h⟩

theorem partials_hessian (hv : Partials 2 v) :
    WeakGradient ⊤ (Weighted.gradient ⊤ v) (Weighted.hessian ⊤ v) := by
  have h₁ := partials_gradient hv
  have h (i : Index) : HasWeakDeriv volume ⊤ [axis i] (Weighted.gradient ⊤ v)
      (fun x => Weighted.hessian ⊤ v x i) := by
    refine weak_components fun j => ?_
    have h := hv.weak ⟨unitIndex j + unitIndex i,Weighted.mem_indices.mpr (by simp)⟩
    have hp := Weighted.coordinateDirections_step (unitIndex j) i
    rw [Weighted.coordinateDirections_unit] at hp
    have hq := (h₁.2 j).of_append (h.perm hp)
    rwa [show (fun x => Weighted.hessian ⊤ v x i j) =
      Weighted.derivative ⊤ (unitIndex j + unitIndex i) v from funext fun x => by
        rw [add_comm]; rfl]
  exact ⟨(h 0).source,h⟩

end Partials
end FrameDerivatives

open FrameDerivatives in
/-- **Lemma `st:fd038-2:frame-derivatives`, first part.** The second derivatives in a smooth
orthonormal frame of a chart metric, with an absolute constant. -/
theorem frame_derivatives : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (g e : Map Mat₃) (v : Map V)
    (p r s : ℝ≥0∞), Elliptic.ScalarChart.Metric g → ContDiff ℝ ∞ e → Orthonormal g e →
    Partials 2 v → 1 ≤ p → r⁻¹ + s⁻¹ = p⁻¹ → MemLp (Dx 2 v) p volume →
    MemLp (classicalGradient e) r volume → MemLp (Dx 1 v) s volume →
      MemLp (dd e v) p volume ∧ eLpNorm (dd e v) p volume ≤ ENNReal.ofReal C *
        (eLpNorm (Dx 2 v) p volume +
          eLpNorm (classicalGradient e) r volume * eLpNorm (Dx 1 v) s volume) := by
  refine ⟨2,by norm_num,fun V _ _ _ g e v p r s hg he ho hv hp hh h₂ h₃ h₁ => ?_⟩
  letI := FiniteDimensional.complete ℝ V
  set G := Weighted.gradient ⊤ v
  set H := Weighted.hessian ⊤ v
  have w₁ := partials_gradient hv
  have w₂ := partials_hessian hv
  have wr := read_weak he w₂
  have loc {W : Type _} [NormedAddCommGroup W] {F : Map W}
      (h : LocallyIntegrableOn F ((⊤ : Elliptic.Region) : Set Point) volume) :
      AEStronglyMeasurable F volume := by
    have h := h.aestronglyMeasurable
    rwa [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at h
  have hm : AEStronglyMeasurable (dd e v) volume :=
    (read_measurable he.continuous fun b => loc (wr.2 b).target).congr (dd_eq he w₁ w₂).symm
  have n₁ : eLpNorm G s volume = eLpNorm (Dx 1 v) s volume := eLpNorm_congr_norm_ae
    (.of_forall fun x => Weighted.gradient_eq_ordered ⊤ v x)
  have n₂ : eLpNorm H p volume = eLpNorm (Dx 2 v) p volume := eLpNorm_congr_norm_ae
    (.of_forall fun x => Weighted.hessian_eq_ordered ⊤ v x)
  have mG : AEStronglyMeasurable G volume := components_measurable fun j => loc (w₁.2 j).target
  have mH : AEStronglyMeasurable H volume := components_measurable fun j => loc (w₂.2 j).target
  have b₁ : eLpNorm (fun x => ‖classicalGradient e x‖ * ‖G x‖) p volume ≤
      eLpNorm (classicalGradient e) r volume * eLpNorm G s volume := by
    have h := holder_bound (μ := volume) hh (B := fun a b : ℝ => a * b)
      (fun a b => (norm_mul a b).le) h₃.1.norm mG.norm
    rwa [eLpNorm_norm,eLpNorm_norm] at h
  have b₂ : eLpNorm (dd e v) p volume ≤ eLpNorm (fun x => (2:ℝ) • ‖H x‖) p volume +
      eLpNorm (fun x => √2 • (‖classicalGradient e x‖ * ‖G x‖)) p volume := by
    refine le_trans ?_ (eLpNorm_add_le (mH.norm.const_smul (2:ℝ))
      ((h₃.1.norm.mul mG.norm).const_smul √2) hp)
    refine eLpNorm_mono_ae ?_
    filter_upwards [dd_eq he w₁ w₂] with x hx
    rw [hx]
    exact (second_norm G H x hg ho).trans (le_abs_self _)
  have hr : √2 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have b₃ : eLpNorm (dd e v) p volume ≤ ENNReal.ofReal 2 * (eLpNorm (Dx 2 v) p volume +
      eLpNorm (classicalGradient e) r volume * eLpNorm (Dx 1 v) s volume) := by
    refine b₂.trans ?_
    change eLpNorm ((2:ℝ) • fun x => ‖H x‖) p volume +
      eLpNorm (√2 • fun x => ‖classicalGradient e x‖ * ‖G x‖) p volume ≤ _
    rw [eLpNorm_const_smul,eLpNorm_const_smul,eLpNorm_norm,n₂,← n₁,mul_add,
      Real.enorm_eq_ofReal (by norm_num),Real.enorm_eq_ofReal (Real.sqrt_nonneg 2)]
    exact add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hr) b₁)
  exact ⟨⟨hm,b₃.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨h₂.2,ENNReal.mul_lt_top h₃.2 h₁.2⟩))⟩,b₃⟩

namespace FrameDerivatives

section Quotient

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The array with the entries `a_i v`. -/
def outer (a : Gradient 3 ℝ) (v : V) : Form V := WithLp.toLp 2 fun i => a i • v

theorem outer_norm (a : Gradient 3 ℝ) (v : V) : ‖outer a v‖ = ‖a‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show outer a v i = a i • v from rfl,norm_smul,mul_pow]

/-- The gradient `n⁻¹ Dw - n⁻² (Dn) w` of a quotient. -/
def quotientGradient (n : Point → ℝ) (w : Map V) (G : Map (Form V)) (x : Point) : Form V :=
  (n x)⁻¹ • G x - (n x ^ 2)⁻¹ • outer (classicalGradient n x) (w x)

variable {n : Point → ℝ} {w : Map V} {G : Map (Form V)}

theorem quotient_weak (hn : ContDiff ℝ ∞ n) (hl : ∀ x, 1/2 ≤ n x) (h : HasWeakGradient ⊤ w G) :
    HasWeakGradient ⊤ (fun x => (n x)⁻¹ • w x) (quotientGradient n w G) := by
  have h₀ (x : Point) : n x ≠ 0 := (one_half_pos.trans_le (hl x)).ne'
  have hq := h.mul_cutoff (hn.inv h₀).contDiffOn
  refine (?_ : (fun x => WithLp.toLp 2 fun j => (n x)⁻¹ • G x j +
    fderiv ℝ (fun y => (n y)⁻¹) x (axis j) • w x) = quotientGradient n w G) ▸ hq
  refine funext fun x => PiLp.ext fun i => Eq.symm ?_
  have hd := ((hasDerivAt_inv (h₀ x)).comp_hasFDerivAt x
    (hn.differentiable (by simp) x).hasFDerivAt).fderiv
  change (n x)⁻¹ • G x i - (n x ^ 2)⁻¹ • (fderiv ℝ n x (axis i) • w x) =
    (n x)⁻¹ • G x i + fderiv ℝ (fun y => (n y)⁻¹) x (axis i) • w x
  rw [show fderiv ℝ (fun y => (n y)⁻¹) x (axis i) = -(n x ^ 2)⁻¹ * fderiv ℝ n x (axis i) from
    DFunLike.congr_fun hd (axis i),neg_mul,neg_smul,mul_smul,sub_eq_add_neg]

theorem quotient_bounds (hn : ContDiff ℝ ∞ n) (hl : ∀ x, 1/2 ≤ n x)
    (hw : AEStronglyMeasurable w volume) (hG : AEStronglyMeasurable G volume) :
    eLpNorm (fun x => (n x)⁻¹ • w x) 6 volume ≤ 2 * eLpNorm w 6 volume ∧
    eLpNorm (quotientGradient n w G) 2 volume ≤ 2 * eLpNorm G 2 volume +
      4 * (eLpNorm (classicalGradient n) 3 volume * eLpNorm w 6 volume) := by
  have hp (x : Point) : 0 < n x := one_half_pos.trans_le (hl x)
  have hc : Continuous fun x => (n x)⁻¹ := hn.continuous.inv₀ fun x => (hp x).ne'
  have hc₂ : Continuous fun x => (n x ^ 2)⁻¹ :=
    (hn.continuous.pow 2).inv₀ fun x => (pow_pos (hp x) 2).ne'
  have hi (x : Point) : (n x)⁻¹ ≤ 2 :=
    (inv_anti₀ one_half_pos (hl x)).trans_eq (by norm_num)
  have h₁ {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : Map W) (p : ℝ≥0∞) :
      eLpNorm (fun x => (n x)⁻¹ • F x) p volume ≤ 2 * eLpNorm F p volume := by
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (f := fun x => (n x)⁻¹ • F x)
      (g := F) (c := 2) (.of_forall fun x => by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp x).le)]
        exact mul_le_mul_of_nonneg_right (hi x) (norm_nonneg _)) p
    rwa [ENNReal.ofReal_ofNat] at h
  have h₂ (F : Map (Form V)) :
      eLpNorm (fun x => (n x ^ 2)⁻¹ • F x) 2 volume ≤ 4 * eLpNorm F 2 volume := by
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume)
      (f := fun x => (n x ^ 2)⁻¹ • F x) (g := F) (c := 4) (.of_forall fun x => by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos (hp x) 2).le)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← inv_pow]
        exact (pow_le_pow_left₀ (inv_nonneg.mpr (hp x).le) (hi x) 2).trans_eq (by norm_num)) 2
    rwa [ENNReal.ofReal_ofNat] at h
  have mo : AEStronglyMeasurable (fun x => outer (classicalGradient n x) (w x)) volume :=
    components_measurable fun i => (((hn.continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable (f := fun x => fderiv ℝ n x (axis i))).smul hw
  have he : (3:ℝ≥0∞)⁻¹ + 6⁻¹ = 2⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have hh := holder_bound (μ := volume) he (B := fun (a : Gradient 3 ℝ) (v : V) => outer a v)
    (fun a v => (outer_norm a v).le) (components_measurable (V := ℝ) (F := classicalGradient n)
      fun i => ((hn.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable (f := fun x => fderiv ℝ n x (axis i))) hw
  refine ⟨h₁ w 6,?_⟩
  exact (eLpNorm_sub_le (hc.aestronglyMeasurable.smul hG) (hc₂.aestronglyMeasurable.smul mo)
    one_le_two).trans (add_le_add (h₁ G 2) ((h₂ _).trans (mul_le_mul_right hh 4)))

end Quotient
end FrameDerivatives

open FrameDerivatives in
/-- **Lemma `st:fd038-2:frame-derivatives`, second part.** Division by a smooth function `n ≥ 1/2`
with `Dn ∈ L³` maps the homogeneous space to itself. -/
theorem quotient_homogeneous {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : Point → ℝ} (hn : ContDiff ℝ ∞ n) (hl : ∀ x, 1/2 ≤ n x)
    (hD : MemLp (classicalGradient n) 3 volume) (w : DotH1 ℝ V) : ∃ z : DotH1 ℝ V,
      (z.value : Map V) =ᵐ[volume] (fun x => (n x)⁻¹ • w.value x) ∧
      (z.gradient : Map (Form V)) =ᵐ[volume] quotientGradient n w.value w.gradient ∧
      eLpNorm z.value 6 volume ≤ 2 * eLpNorm w.value 6 volume ∧
      eLpNorm z.gradient 2 volume ≤ 2 * eLpNorm w.gradient 2 volume +
        4 * (eLpNorm (classicalGradient n) 3 volume * eLpNorm w.value 6 volume) := by
  have hv := Lp.memLp w.value
  have hg := Lp.memLp w.gradient
  have hb := quotient_bounds hn hl hv.1 hg.1
  have hw := quotient_weak hn hl w.weak
  have hm {W : Type _} [NormedAddCommGroup W] {F : Map W}
      (h : LocallyIntegrableOn F ((⊤ : Elliptic.Region) : Set Point) volume) :
      AEStronglyMeasurable F volume := by
    have h := h.aestronglyMeasurable
    rwa [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at h
  obtain ⟨z,h₁,h₂⟩ := Sobolev.Homogeneous.exists_representative ℝ hw
    ⟨hm hw.1,hb.1.trans_lt (ENNReal.mul_lt_top (by finiteness) hv.2)⟩
    ⟨components_measurable fun j => hm (hw.2 j).target,hb.2.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by finiteness) hg.2,ENNReal.mul_lt_top (by finiteness)
        (ENNReal.mul_lt_top hD.2 hv.2)⟩)⟩
  exact ⟨z,h₁,h₂,(eLpNorm_congr_ae h₁).trans_le hb.1,(eLpNorm_congr_ae h₂).trans_le hb.2⟩

end Curvature.Connection.Temporal
