import Curvature.Sharp.Frame.Characterization

/-!
# Smooth finite-energy sections

A smooth section of finite energy need not have compact support.
The adjoint test supplies the support needed for the integration
by parts formula. The resulting section and derivative classes
therefore belong to the same closed graph.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Heat.Plane.BundleData
variable (B : BundleData) {c : ℝ} (P : Comparable c)
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

theorem smooth_weak {s : B.Section} (hs : B.SmoothOn s univ)
    (hu : B.coords.Mem 2 P.μ s) (hw : (B.formCoords P).Mem 2 P.μ (B.cov s)) :
    B.Weak P (B.coords.classOf hu) ((B.formCoords P).classOf hw) := by
  intro z
  have h₁ := ((B.formCoords P).pairing hw (B.form_test_mem P 2 z)).2
  simp only [B.form_encode_pair] at h₁
  have h₂ := (B.coords.pairing hu (B.test_mem P 2 (B.adjoint P z))).2
  simp only [B.encode,LinearIsometryEquiv.inner_map_map] at h₂
  exact h₁.trans ((B.parts_integral P hs (fun i => (z.property i).1)
    (.inr (B.form_supported z))).trans h₂.symm)

end Curvature.Heat.Plane.BundleData

namespace Curvature.Sharp.Frame.Leaf
open Sobolev (L2Class axis Complexified)
open Sobolev.Complexified (embed)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000

variable {K : ℝ} (L : Leaf K)
variable {r : ℕ} {f : X → ListSpace r}

theorem derivative_mem (hf : ContDiff ℝ ∞ f) (hw : MemLp (L.gradLength f) 2 L.P.μ) :
    ((L.bundle r).formCoords L.P).Mem 2 L.P.μ ((L.bundle r).cov (L.pureSection f)) := by
  let B := L.bundle r
  refine (B.form_mem_iff L.P _ _).mpr ⟨fun i =>
    B.borel_of_smooth (B.smooth_cov isOpen_univ ((L.pure_smooth f).mpr hf) i),?_⟩
  have he (x : X) : B.cov (L.pureSection f) x = fun i => embed (L.derivative f x (axis i)) :=
    funext fun i => L.pureSection_cov f x i
  exact hw.ae_eq (.of_forall fun x => congrArg (fun z => ‖L.P.orthogonal x (B.Fibre x) z‖)
    (he x).symm)

set_option maxHeartbeats 1600000 in
theorem smooth_graph (hf : ContDiff ℝ ∞ f) (hu : MemLp f 2 L.P.μ)
    (hw : MemLp (L.gradLength f) 2 L.P.μ) :
    ∃ v : L.Space r, ⇑(L.include₁ r v) =ᵐ[L.P.μ] f ∧
      (L.gradient₁ r v).val = ((L.bundle r).formCoords L.P).classOf (L.derivative_mem hf hw) ∧
      ‖v‖ = L.testNorm f := by
  let B := L.bundle r
  have hs := (L.pure_smooth f).mpr hf
  have hF := (L.pure_mem f).mpr ⟨hf.continuous.measurable,hu⟩
  have hW := L.derivative_mem hf hw
  have hreal : B.coords.classOf hF ∈ (B.sectionConj L.P).fixed := by
    refine (B.fixed_class L.P hF).mpr ?_
    rw [pureSection,Heat.Plane.BundleData.im_complex]
    exact .of_forall fun _ => rfl
  have hreal' : (B.formCoords L.P).classOf hW ∈ (B.covectorConj L.P).fixed := by
    refine (B.fixed_form_class L.P hW).mpr (.of_forall fun x i => ?_)
    have he := L.pureSection_cov f x i
    have hr : Heat.Plane.Fibre.imag (embed (L.derivative f x (axis i))) = 0 := by
      simpa only [Complexified.ofPair,map_zero,smul_zero,add_zero] using
        Heat.Plane.Fibre.imag_ofPair (L.derivative f x (axis i)) 0
    exact (congrArg Heat.Plane.Fibre.imag he).trans hr
  let w : B.realG L.P := ⟨_,hreal'⟩
  let u : B.realH L.P := ⟨_,hreal⟩
  have he : B.WeakReal L.P u w := fun z _ => congrArg Complex.re (B.smooth_weak L.P hs hF hW z)
  obtain ⟨v,hv,hv',hn⟩ := B.weak_real_domain L.P he
  have hval : ⇑(L.include₁ r v) =ᵐ[L.P.μ] f := by
    have hc := (L.include₁_value v).trans hv
    have hq := (B.coords.classOf_eq_iff ((L.pure_mem (L.include₁ r v)).mpr
      ⟨(Lp.stronglyMeasurable _).measurable,Lp.memLp _⟩) hF).mp hc
    exact hq.mono fun x hx => (embed (E := ListSpace r)).injective
      ((L.pureSection_apply _ x).symm.trans (hx.trans (L.pureSection_apply _ x)))
  refine ⟨v,hval,hv',?_⟩
  have hm : ‖u.val‖ = (eLpNorm f 2 L.P.μ).toReal := by
    refine (B.section_norm L.P hF).trans ?_
    rw [← eLpNorm_norm f]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Eventually.of_forall fun x =>
      (congrArg norm (L.pureSection_apply f x)).trans (embed.norm_map _)))
  have ht : ‖w.val‖ = (eLpNorm (L.gradLength f) 2 L.P.μ).toReal := by
    refine (B.covector_norm L.P hW).trans ?_
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae (.of_forall fun x => ?_))
    have hh : B.cov (L.pureSection f) x = fun i => embed (L.derivative f x (axis i)) :=
      funext fun i => L.pureSection_cov f x i
    exact congrArg (fun z => ‖L.P.orthogonal x (B.Fibre x) z‖) hh
  change ‖v.val‖ = _
  rw [testNorm,← hm,← ht,← hn,Real.sqrt_sq (norm_nonneg _)]

end Curvature.Sharp.Frame.Leaf
