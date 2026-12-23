import Curvature.Initial.Cap.Outer.Calculus
import Curvature.Optical.Buffer.GraphChart
import Curvature.Optical.Buffer.ShortArc
import Curvature.Optical.PhaseSlab.AngularCommute

/-!
# Calculus along the short arc

For `st:a19-optical-buffer:freezing`, step 1. A function of the point and the angle is extended
radially in the angle. The chain rule along the arc then follows from the calculus on ℝ³ × ℝ³. In
the parallel frame the derivative of `d_ϑf(e_i)` is `(∇^σd_ϑf)(γ̇,e_i)`. The label maps of the
frames form a smooth family of diffeomorphisms, and so do their inverses.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Initial.Cap.Outer (lift radial_zero)
open Initial.Coercivity (radial radial_unit)
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label)
open PhaseSlab (roundH radial_smooth_at)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- A smooth family of bijections with invertible differentials has a smooth family of inverses. -/
theorem family_inverse {P E V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (e : V ≃L[ℝ] E) {F : P × E → V}
    (hF : ContDiff ℝ ∞ F) {σ : P → V → E} (hl : ∀ y x, σ y (F (y,x)) = x)
    (hr : ∀ y v, F (y,σ y v) = v)
    (hi : ∀ y x, (fderiv ℝ (fun x => F (y,x)) x).IsInvertible) :
    ContDiff ℝ ∞ fun q : P × V => σ q.1 q.2 := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  obtain ⟨y,v⟩ := q
  have hF' : ContDiff ℝ ∞ fun q => e (F q) := e.contDiff.comp hF
  have hi' : (fderiv ℝ (fun x => e (F (y,x))) (σ y v)).IsInvertible := by
    have h1 : DifferentiableAt ℝ (fun x => F (y,x)) (σ y v) :=
      (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have h2 := (e.hasFDerivAt.comp (σ y v) h1.hasFDerivAt).fderiv
    rw [show (fun x => e (F (y,x))) = e ∘ fun x => F (y,x) from rfl,h2]
    exact (ContinuousLinearMap.isInvertible_equiv (f := e)).comp (hi y _)
  obtain ⟨U,W,H,-,-,-,hW,hq,hH,-,hH'⟩ :=
    parameter_inverse isOpen_univ (mem_univ (y,σ y v)) hF'.contDiffOn hi'
  have hq' : (y,e v) ∈ W := by
    have h := hq
    rwa [show F (y,σ y v) = v from hr y v] at h
  have hc : ContDiff ℝ ∞ fun q : P × V => (q.1,e q.2) :=
    contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
  refine (ContDiffAt.comp (g := H) (y,v) (hH.contDiffAt (hW.mem_nhds hq'))
    hc.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hq')] with z hz
  have h1 : F (z.1,H (z.1,e z.2)) = z.2 := e.injective (hH' _ hz).2
  calc σ z.1 z.2 = σ z.1 (F (z.1,H (z.1,e z.2))) := by rw [h1]
    _ = _ := hl _ _

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {f : Space × Sphere → E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem lift_unit (f : Space × Sphere → E) (x : Space) (θ : Sphere) :
    lift f (x,θ.val) = f (x,θ) := congrArg (fun ν => f (x,ν)) (radial_unit θ)

/-- The radial extension has the regularity of the function away from the origin. -/
theorem lift_smoothAt (hn : n ≤ ∞) (hf : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) n f)
    {q : Space × Space} (hq : q.2 ≠ 0) : ContDiffAt ℝ n (lift f) q := by
  have h1 : ContMDiffAt 𝓘(ℝ,Space × Space) (𝓡 2) n (fun q : Space × Space => radial q.2) q :=
    ((radial_smooth_at hq).of_le hn).comp q contDiff_snd.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ,Space × Space) (𝓘(ℝ,Space).prod (𝓡 2)) n
      (fun q : Space × Space => (q.1,radial q.2)) q :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk h1
  exact (hf.contMDiffAt.comp q h2).contDiffAt

variable (hf : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) 1 f)
include hf

theorem lift_differentiable (x : Space) (θ : Sphere) :
    DifferentiableAt ℝ (lift f) (x,θ.val) :=
  (lift_smoothAt (by simp) hf (ne_zero_of_mem_unit_sphere θ)).differentiableAt one_ne_zero

/-- The spatial derivative through the radial extension. -/
theorem fderiv_lift (x : Space) (θ : Sphere) (w : Space) :
    fderiv ℝ (fun y => f (y,θ)) x w = fderiv ℝ (lift f) (x,θ.val) (w,0) := by
  have h := HasFDerivAt.comp (g := lift f) (f := fun y : Space => (y,θ.val)) x
    (lift_differentiable hf x θ).hasFDerivAt (hasFDerivAt_prodMk_left x θ.val)
  have he : lift f ∘ (fun y => (y,θ.val)) = fun y => f (y,θ) := funext fun y => lift_unit f y θ
  rw [he] at h
  rw [h.fderiv]
  rfl

/-- The angular derivative through the radial extension. -/
theorem angularD_lift (x : Space) (θ : Sphere) (e : planeAt θ) :
    angularD (fun ν => f (x,ν)) θ e = fderiv ℝ (lift f) (x,θ.val) (0,e.val) := by
  have h := HasFDerivAt.comp (g := lift f) (f := fun z : Space => (x,z)) θ.val
    (lift_differentiable hf x θ).hasFDerivAt (hasFDerivAt_prodMk_right x θ.val)
  have h1 := AngularCutoff.Arcs.angularD_ambient (f := fun ν => f (x,ν)) h.differentiableAt
    (.of_forall fun ν => lift_unit f x ν) e
  rw [h1,h.fderiv]
  rfl

end Extension

namespace ShortPair

variable {α ν : Sphere} (h : ShortPair α ν) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ}

/-- The chain rule along a moving point and the arc, for a C¹ function of the point and the
angle. -/
theorem hasDeriv_along {f : Space × Sphere → E}
    (hf : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) 1 f) {x : ℝ → Space} {x' : Space}
    (hx : HasDerivAt x x' τ) : HasDerivAt (fun s => f (x s,h.arc s))
      (fderiv ℝ (fun y => f (y,h.arc τ)) (x τ) x' +
        angularD (fun θ => f (x τ,θ)) (h.arc τ) (h.basis τ 0)) τ := by
  have h1 := HasFDerivAt.comp_hasDerivAt (l := lift f) τ
    (lift_differentiable hf (x τ) (h.arc τ)).hasFDerivAt (hx.prodMk (h.arc_deriv τ))
  have he : lift f ∘ (fun s => (x s,(h.arc s).val)) = fun s => f (x s,h.arc s) :=
    funext fun s => lift_unit f (x s) (h.arc s)
  rw [he] at h1
  rw [fderiv_lift hf,angularD_lift hf,← map_add,Prod.mk_add_mk,add_zero,zero_add,h.basis_apply]
  exact h1

theorem contDiff_along {f : Space × Sphere → E}
    (hf : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) 1 f) {x : ℝ → Space} (hx : ContDiff ℝ 1 x) :
    ContDiff ℝ 1 fun s => f (x s,h.arc s) := by
  refine contDiff_iff_contDiffAt.mpr fun s => ?_
  have h1 := ContDiffAt.comp (g := lift f) s
    (lift_smoothAt (by simp) hf (q := (x s,(h.arc s).val)) (ne_zero_of_mem_unit_sphere _))
    (hx.contDiffAt.prodMk ((h.arc_smooth.of_le (by simp)).contDiffAt))
  exact h1.congr_of_eventuallyEq (.of_forall fun s => (lift_unit f (x s) (h.arc s)).symm)

include h in
theorem frameVec_deriv (i : Fin 2) :
    ∃ c : ℝ, HasDerivAt (fun s => frameVec α ν s i) (c • (h.arc τ).val) τ := by
  fin_cases i
  · refine ⟨-1,?_⟩
    rw [neg_one_smul]
    exact h.tangent_deriv τ
  · refine ⟨0,?_⟩
    rw [zero_smul]
    exact hasDerivAt_const τ (cross α.val (arcDir α ν))

/-- The round Hessian through the radial extension. -/
theorem roundH_radial (g : Sphere → E) (θ : Sphere) (v e : planeAt θ) :
    roundH g θ v e = fderiv ℝ (fderiv ℝ (g ∘ radial)) θ.val v.val e.val -
      fderiv ℝ (g ∘ radial) θ.val (⟪v.val,e.val⟫ • θ.val) := rfl

private theorem curve_deriv {G : Space → E} {c v : ℝ → Space} {c' : Space} {r : ℝ}
    (hG : DifferentiableAt ℝ (fderiv ℝ G) (c τ)) (hc : HasDerivAt c c' τ)
    (hv : HasDerivAt v (r • c τ) τ) (h0 : fderiv ℝ G (c τ) (c τ) = 0) :
    HasDerivAt (fun s => fderiv ℝ G (c s) (v s)) (fderiv ℝ (fderiv ℝ G) (c τ) c' (v τ)) τ := by
  have h1 := (hG.hasFDerivAt.comp_hasDerivAt τ hc).clm_apply hv
  refine h1.congr_deriv ?_
  rw [map_smul,Function.comp_apply,h0,smul_zero,add_zero]

/-- In the parallel frame `d/dτ (d_ϑg(e_i)) = (∇^σd_ϑg)(γ̇,e_i)`. -/
theorem frame_deriv {g : Sphere → E} (hg : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ g) (i : Fin 2) :
    HasDerivAt (fun s => angularD g (h.arc s) (h.basis s i))
      (roundH g (h.arc τ) (h.basis τ 0) (h.basis τ i)) τ := by
  have hG (θ : Sphere) : ContDiffAt ℝ ∞ (g ∘ radial) θ.val :=
    (hg.contMDiffAt.comp θ.val (radial_smooth_at (ne_zero_of_mem_unit_sphere θ))).contDiffAt
  have hd (θ : Sphere) : DifferentiableAt ℝ (g ∘ radial) θ.val := (hG θ).differentiableAt (by simp)
  have he : (fun s => angularD g (h.arc s) (h.basis s i)) =
      fun s => fderiv ℝ (g ∘ radial) (h.arc s).val (frameVec α ν s i) := funext fun s => by
    rw [AngularCutoff.Arcs.angularD_ambient (f := g) (hd (h.arc s))
      (.of_forall fun w => by rw [Function.comp_apply,radial_unit]),h.basis_apply]
  obtain ⟨c,hc⟩ := h.frameVec_deriv (τ := τ) i
  have h0 : fderiv ℝ (g ∘ radial) (h.arc τ).val (h.arc τ).val = 0 := radial_zero (hd (h.arc τ))
  have h2 : DifferentiableAt ℝ (fderiv ℝ (g ∘ radial)) (h.arc τ).val :=
    ((hG (h.arc τ)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h3 := curve_deriv (c := fun s => (h.arc s).val) h2 (h.arc_deriv τ) hc h0
  have h4 : roundH g (h.arc τ) (h.basis τ 0) (h.basis τ i) =
      fderiv ℝ (fderiv ℝ (g ∘ radial)) (h.arc τ).val (tangent α ν τ) (frameVec α ν τ i) := by
    rw [roundH_radial,map_smul,h0,smul_zero,sub_zero,h.basis_apply,h.basis_apply]
    rfl
  rw [he,h4]
  exact h3

theorem smooth_along {f : Space × Sphere → E}
    (hf : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) ∞ f) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => f (z.2,h.arc z.1)) ∧
      ∀ i, ContDiff ℝ ∞ fun z : ℝ × Space =>
        angularD (fun θ => f (z.2,θ)) (h.arc z.1) (h.basis z.1 i) := by
  have ha : ContDiff ℝ ∞ fun z : ℝ × Space => (z.2,(h.arc z.1).val) :=
    contDiff_snd.prodMk (h.arc_smooth.comp contDiff_fst)
  have hs (z : ℝ × Space) : ContDiffAt ℝ ∞ (lift f) (z.2,(h.arc z.1).val) :=
    lift_smoothAt le_rfl hf (ne_zero_of_mem_unit_sphere _)
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_,fun i => contDiff_iff_contDiffAt.mpr fun z => ?_⟩
  · exact (ContDiffAt.comp (g := lift f) z (hs z) ha.contDiffAt).congr_of_eventuallyEq
      (.of_forall fun z => (lift_unit f z.2 (h.arc z.1)).symm)
  · have hv : ContDiff ℝ ∞ fun s => frameVec α ν s i := by
      fin_cases i
      · change ContDiff ℝ ∞ fun s => -Real.sin s • α.val + Real.cos s • arcDir α ν
        fun_prop
      · exact contDiff_const
    have h1 := ContDiffAt.comp (g := fderiv ℝ (lift f)) z
      ((hs z).fderiv_right (m := ∞) (by simp)) ha.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × Space => ((0:Space),frameVec α ν z.1 i)) z :=
      (contDiff_const.prodMk (hv.comp contDiff_fst)).contDiffAt
    refine (h1.clm_apply h2).congr_of_eventuallyEq (.of_forall fun z => ?_)
    change angularD (fun θ => f (z.2,θ)) (h.arc z.1) (h.basis z.1 i) =
      fderiv ℝ (lift f) (z.2,(h.arc z.1).val) (0,frameVec α ν z.1 i)
    rw [angularD_lift (hf.of_le (by simp)),h.basis_apply]

end ShortPair

namespace BufferSlab

variable {S Λ A : ℝ} (B : BufferSlab S Λ) {t : ℝ}

/-- At a fixed time the phase is smooth in the point and the angle. -/
theorem phase_joint (ht : t ∈ Icc 0 S) :
    ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ fun q : Space × Sphere => B.u (t,q.1,q.2) := by
  have h1 := PhaseSlab.directionPhase_smooth B.phase (χ := OpenPartialHomeomorph.refl Space)
    (contDiffGroupoid ∞ 𝓘(ℝ,Space)).id_mem_maximalAtlas
  have h2 : ContDiffOn ℝ ∞ (lift fun q : Space × Sphere => B.u (t,q.1,q.2))
      (univ ×ˢ {(0:Space)}ᶜ) :=
    ContDiffOn.comp (g := PhaseSlab.directionPhase B.phase (OpenPartialHomeomorph.refl Space)) h1
      (f := fun q : Space × Space => ((t,q.1),q.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨AngularGeometry.NormalSlab.mem_patchK.mpr ⟨ht,mem_univ _⟩,hq.2⟩
  intro q
  have h3 : ContDiffAt ℝ ∞ (lift fun q : Space × Sphere => B.u (t,q.1,q.2)) (q.1,q.2.val) :=
    h2.contDiffAt ((isOpen_univ.prod isOpen_compl_singleton).mem_nhds
      ⟨mem_univ _,ne_zero_of_mem_unit_sphere q.2⟩)
  have h4 : ContMDiffAt (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,Space × Space) ∞
      (fun q : Space × Sphere => (q.1,q.2.val)) q :=
    contMDiffAt_fst.prodMk_space
      ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q contMDiffAt_snd)
  exact (ContMDiffAt.comp (g := lift fun q : Space × Sphere => B.u (t,q.1,q.2)) q h3.contMDiffAt
    h4).congr_of_eventuallyEq (.of_forall fun q =>
      (lift_unit (fun q : Space × Sphere => B.u (t,q.1,q.2)) q.1 q.2).symm)

end BufferSlab
end Curvature.Optical.Buffer
