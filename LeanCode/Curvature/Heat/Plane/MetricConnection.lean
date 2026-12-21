import Curvature.Heat.Plane.Connection

/-!
# The product rule and Hermitian compatibility

Definition 22.10(2) (`st:heat-a:plane`). All inner products below put
the first TeX argument second in mathlib. Compatibility holds at each
point in every real tangent direction.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped Bundle ContDiff Manifold Topology
noncomputable section

namespace Curvature.Heat.Plane.BundleData
open Sobolev Complexified

local notation "I" => 𝓘(ℝ, X)

variable (B : BundleData) {U : Set X} {x : X}

def weight (a : X → ℝ) (s : B.Section) : B.Section := fun x => (a x : ℂ) • s x

theorem re_weight (a : X → ℝ) (s : B.Section) :
    B.re (B.weight a s) = a • B.re s := by
  funext x
  simp [weight,re]

theorem im_weight (a : X → ℝ) (s : B.Section) :
    B.im (B.weight a s) = a • B.im s := by
  funext x
  simp only [weight,im,Fibre.imag_smul,Complex.ofReal_re,Complex.ofReal_im,
    zero_smul,add_zero]
  rfl

theorem smooth_weight {a : X → ℝ} {s : B.Section} (ha : ContDiffOn ℝ ∞ a U)
    (hs : B.SmoothOn s U) : B.SmoothOn (B.weight a s) U := by
  have H := contMDiffOn_iff_contDiffOn.mpr ha
  rw [SmoothOn,B.re_weight,B.im_weight]
  exact ⟨H.smul_section hs.1,H.smul_section hs.2⟩

theorem test_weight {a : X → ℝ} {s : B.Section} (ha : ContDiff ℝ ∞ a)
    (hs : s ∈ B.tests) : B.weight a s ∈ B.tests := by
  refine ⟨B.smooth_weight ha.contDiffOn hs.1,?_⟩
  obtain ⟨K,hK,h⟩ := hs.2
  exact ⟨K,hK,fun x hx => by rw [weight,h x hx,smul_zero]⟩

theorem leibniz {a : X → ℝ} {s : B.Section} (ho : IsOpen U) (hx : x ∈ U)
    (ha : ContDiffOn ℝ ∞ a U) (hs : B.SmoothOn s U) (v : X) :
    B.along (B.weight a s) x v =
      (a x : ℂ) • B.along s x v + (fderiv ℝ a x v : ℂ) • s x := by
  obtain ⟨hr,hi⟩ := B.regularAt hs ho hx
  have hd := ((ha.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).mdifferentiableAt
  have hh : mvfderiv I a x v = fderiv ℝ a x v := by
    rw [mvfderiv,mfderiv_eq_fderiv]
    rfl
  have h (u : B.RealSection) (hu : B.RegularAt u x) :
      B.D (a • u) x v = a x • B.D u x v + fderiv ℝ a x v • u x := by
    rw [B.D.isCovariantDerivativeOnUniv.leibniz hu hd,← hh]
    rfl
  rw [along,B.re_weight,B.im_weight,h _ hr,h _ hi,along]
  have e : s x = ofPair (B.re s x) (B.im s x) := (Fibre.assemble _).symm
  rw [e,Fibre.smul_pair,Fibre.smul_pair,Fibre.add_pair]
  simp

private def realPair (s t : B.RealSection) (x : X) := inner ℝ (s x) (t x)

private theorem real_pair_smooth {s t : B.RealSection} (hs : B.RealSmooth s U)
    (ht : B.RealSmooth t U) : ContDiffOn ℝ ∞ (B.realPair s t) U :=
  contMDiffOn_iff_contDiffOn.mp (ContMDiffOn.inner_bundle (b := id) (v := s) (w := t) hs ht)

private theorem real_rule {s t : B.RealSection} (hs : B.RegularAt s x)
    (ht : B.RegularAt t x) (v : X) :
    fderiv ℝ (B.realPair s t) x v =
      inner ℝ (B.D s x v) (t x) + inner ℝ (s x) (B.D t x v) := by
  have h := B.compatible.mvfderiv_inner_eq (fun _ => v) hs ht
  rw [mvfderiv,mfderiv_eq_fderiv] at h
  exact h

private theorem pair_eq (s t : B.Section) :
    (fun x => inner ℂ (t x) (s x)) =
    fun x => ((B.realPair (B.re s) (B.re t) x + B.realPair (B.im s) (B.im t) x : ℝ) : ℂ) +
      Complex.I * ((B.realPair (B.im s) (B.re t) x - B.realPair (B.re s) (B.im t) x : ℝ) : ℂ) :=
  funext fun _ => Fibre.pairing _ _

theorem smooth_pair {s t : B.Section} (hs : B.SmoothOn s U) (ht : B.SmoothOn t U) :
    ContDiffOn ℝ ∞ (fun x => inner ℂ (t x) (s x)) U := by
  rw [B.pair_eq]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((B.real_pair_smooth hs.1 ht.1).add (B.real_pair_smooth hs.2 ht.2))).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((B.real_pair_smooth hs.2 ht.1).sub (B.real_pair_smooth hs.1 ht.2))))

/-- Real compatibility of the original connection implies compatibility
of its complexification with the first-linear Hermitian inner product. -/
theorem metric_rule {s t : B.Section} (ho : IsOpen U) (hx : x ∈ U)
    (hs : B.SmoothOn s U) (ht : B.SmoothOn t U) (v : X) :
    fderiv ℝ (fun y => inner ℂ (t y) (s y)) x v =
      inner ℂ (t x) (B.along s x v) + inner ℂ (B.along t x v) (s x) := by
  have h {u w : B.RealSection} (hu : B.RealSmooth u U) (hw : B.RealSmooth w U) :
      HasFDerivAt (B.realPair u w) (fderiv ℝ (B.realPair u w) x) x :=
    (((B.real_pair_smooth hu hw).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
  have h₁ := Complex.ofRealCLM.hasFDerivAt.comp x ((h hs.1 ht.1).add (h hs.2 ht.2))
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp x ((h hs.2 ht.1).sub (h hs.1 ht.2))
  obtain ⟨sr,si⟩ := B.regularAt hs ho hx
  obtain ⟨tr,ti⟩ := B.regularAt ht ho hx
  rw [B.pair_eq]
  refine (DFunLike.congr_fun (h₁.add (h₂.const_mul Complex.I)).fderiv v).trans ?_
  rw [Fibre.pairing (B.along s x v),Fibre.pairing (s x)]
  simp only [add_apply,sub_apply,
    ContinuousLinearMap.comp_apply,smul_apply,Complex.ofRealCLM_apply,
    B.real_rule sr tr,B.real_rule si ti,B.real_rule si tr,B.real_rule sr ti,
    along,realPart_ofPair,Fibre.imag_ofPair,
    Complex.ofReal_add,Complex.ofReal_sub]
  unfold re im
  ring

theorem norm_continuous {s : B.Section} (hs : B.SmoothOn s univ) :
    Continuous (fun x => ‖s x‖) := by
  have h := (Complex.continuous_re.comp (contDiffOn_univ.mp (B.smooth_pair hs hs)).continuous).sqrt
  simpa [Function.comp_def,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] using h

end Curvature.Heat.Plane.BundleData
