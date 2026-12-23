import Curvature.Optical.FixedFace.Null

/-!
# The cylinder of a fixed face

For `st:fm109-2:fixed-face-data`. The map `(t,y) ↦ Φ_t(v,y)` on `[0,s] × ℝ²` is a smooth
diffeomorphism onto the level `{U = v}` over `[0,s]` with time derivative nL. This is the data of
the Riemannian cylinder for the phase `u = -U` at `u₀ = -v`, with `N = V`, the cylinder metric
`n²dt² + γ_t` and the measure `dν_H = n dt dA_t`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase (Product)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "𝓑" => 𝓘(ℝ,Base)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ} {z : Base}

/-- The point `(t,Φ_t(v,y))` of the slab. -/
def faceIn (z : Base) : ChartPoint := (z.1,C.Φ z.1 (v,z.2))

/-- The point `(t,Φ_t(v,y))` of the manifold. -/
def face (z : Base) : Carrier B := point B (C.faceIn v z)

theorem faceIn_mem (hz : z.1 ∈ Icc 0 S) : C.faceIn v z ∈ Lapse.slab S := ⟨hz,mem_univ _⟩

theorem incl_face (hz : z.1 ∈ Icc 0 S) : incl (C.face v z) = C.faceIn v z :=
  incl_point (C.faceIn_mem v hz)

theorem faceIn_smooth : Slab.Smooth (Icc 0 S) (C.faceIn v) := by
  intro z hz
  obtain ⟨U,G,ho,hu,hG,hg⟩ := (C.joint (z.1,(v,z.2)) ⟨hz.1,mem_univ _⟩).open_extension
  let j : Base → ℝ × (ℝ × X) := fun z => (z.1,(v,z.2))
  have hj : ContDiff ℝ ∞ j := contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  refine Slab.germ_iff.mpr ⟨j ⁻¹' U,fun z => (z.1,G (j z)),ho.preimage hj.continuous,hu,
    contDiff_fst.contDiffOn.prodMk (hG.comp hj.contDiffOn fun _ h => h),fun y hy => ?_⟩
  exact Prod.ext rfl (hg ⟨⟨hy.1.1,mem_univ _⟩,hy.2⟩)

variable (hs : s ∈ Ioc 0 S)
include hs

theorem times_mem (hz : z ∈ domain s) : z.1 ∈ Icc 0 S := ⟨hz.1.1,hz.1.2.trans hs.2⟩

theorem domain_unique : UniqueDiffOn ℝ (domain s) :=
  (uniqueDiffOn_Icc hs.1).prod uniqueDiffOn_univ

theorem face_eq : EqOn (incl ∘ C.face v) (C.faceIn v) (domain s) := fun _ hz =>
  C.incl_face v (times_mem hs hz)

theorem faceIn_on : ContDiffOn ℝ ∞ (C.faceIn v) (domain s) :=
  (C.faceIn_smooth v).smooth.mono fun _ hz => ⟨times_mem hs hz,mem_univ _⟩

theorem face_smooth : ContMDiffOn 𝓑 A ∞ (C.face v) (domain s) := fun z hz =>
  smooth_into (J := (product B).domain)
    ((((C.faceIn_on v hs) z hz).congr (C.face_eq v hs) (C.face_eq v hs hz)).contMDiffWithinAt)

theorem face_extension (hz : z ∈ domain s) (a : Carrier B)
    (ha : C.face v z ∈ (extChartAt A a).source) :
    Coarea.ExtendsAt ∞ (domain s) z (extChartAt A a ∘ C.face v) := by
  obtain ⟨U,G,ho,hu,hG,hg⟩ :=
    (C.faceIn_smooth v z ⟨times_mem hs hz,mem_univ _⟩).open_extension
  exact chart_extension hz ⟨G,U,ho,hu,hG,fun y hy =>
    (hg ⟨⟨times_mem hs hy.1,mem_univ _⟩,hy.2⟩).trans (C.face_eq v hs hy.1).symm⟩ ha

/-- The differential of the face map in the coordinates of the slab. -/
theorem face_deriv (hz : z ∈ domain s) (w : Base) :
    dι (C.face v z) (mfderivWithin 𝓑 A (C.face v) (domain s) z w) =
      fderivWithin ℝ (C.faceIn v) (domain s) z w := by
  have hd := (C.face_smooth v hs z hz).mdifferentiableWithinAt (by simp)
  have hu : UniqueMDiffWithinAt 𝓑 (domain s) z := (domain_unique hs z hz).uniqueMDiffWithinAt
  have h := mfderivWithin_comp z (g := (incl : Carrier B → ChartPoint)) (u := univ)
    ((incl_smooth.mdifferentiable (by simp) _).mdifferentiableWithinAt) hd (mapsTo_univ _ _) hu
  rw [mfderivWithin_univ,mfderivWithin_eq_fderivWithin,
    fderivWithin_congr (C.face_eq v hs) (C.face_eq v hs hz)] at h
  exact (DFunLike.congr_fun h w).symm

theorem faceIn_time (hz : z ∈ domain s) : fderivWithin ℝ (C.faceIn v) (domain s) z (1,0) =
    B.n (C.faceIn v z) • L B C.U (C.faceIn v z) := by
  have hd := (((C.faceIn_on v hs) z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hj : HasDerivWithinAt (fun r : ℝ => ((r,z.2) : Base)) (1,0) (Icc 0 s) z.1 :=
    (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)
  have hm : MapsTo (fun r : ℝ => ((r,z.2) : Base)) (Icc 0 s) (domain s) := by
    intro r hr
    exact mk_mem_prod hr (mem_univ _)
  have h := hd.comp_hasDerivWithinAt z.1 hj hm
  exact (uniqueDiffOn_Icc hs.1 z.1 hz.1).eq_deriv _ h
    ((C.velocity z.1 (times_mem hs hz) (v,z.2)).mono (Icc_subset_Icc_right hs.2))

theorem faceIn_space (hz : z ∈ domain s) (w : X) :
    fderivWithin ℝ (C.faceIn v) (domain s) z (0,w) =
      (0,fderiv ℝ (C.Φ z.1) (v,z.2) (0,w)) := by
  have hd := (((C.faceIn_on v hs) z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hm (y : X) : ((z.1,y) : Base) ∈ domain s := ⟨hz.1,mem_univ _⟩
  have h := hd.comp_hasFDerivAt z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2) (.of_forall hm)
  have hΦ := ((C.Φ z.1).contMDiff.contDiff.differentiable (by simp) (v,z.2)).hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) v z.2)
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_const z.1 z.2).prodMk hΦ)) w

theorem face_velocity (hz : z ∈ domain s) : mfderivWithin 𝓑 A (C.face v) (domain s) z (1,0) =
    lapse A (metric B) (clock B) (C.face v z) •
      Cylinder.L A (metric B) (clock B) C.u (C.face v z) := by
  apply (incl_invertible (C.face v z)).injective
  rw [C.face_deriv v hs hz,map_smul,C.L_cylinder,lapse_eq,C.incl_face v (times_mem hs hz)]
  exact C.faceIn_time v hs hz

theorem face_bijective : BijOn (C.face v) (domain s)
    {p | C.u p = -v ∧ clock B p ∈ Icc 0 s} := by
  refine ⟨fun z hz => ?_,fun z hz w hw h => ?_,fun p hp => ?_⟩
  · have he := C.incl_face v (times_mem hs hz)
    refine ⟨?_,?_⟩
    · rw [u,he]
      exact congrArg Neg.neg (C.level z.1 (times_mem hs hz) (v,z.2))
    · have h : clock B (C.face v z) = z.1 := congrArg Prod.fst he
      rw [h]
      exact hz.1
  · have H := congrArg incl h
    rw [C.incl_face v (times_mem hs hz),C.incl_face v (times_mem hs hw)] at H
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp H
    dsimp only [faceIn] at h₁ h₂
    rw [h₁] at h₂
    have h₃ : ((v,z.2) : ℝ × X) = (v,w.2) := (C.Φ w.1).injective h₂
    exact Prod.ext h₁ (Prod.ext_iff.mp h₃).2
  · have hp' := mem_slab p
    let w := (C.Φ (incl p).1).symm (incl p).2
    have hw : C.Φ (incl p).1 w = (incl p).2 := (C.Φ _).apply_symm_apply _
    have h1 : w.1 = v := by
      rw [← C.level _ hp'.1 w,hw]
      exact neg_injective hp.1
    refine ⟨((incl p).1,w.2),⟨hp.2,mem_univ _⟩,incl_injective ?_⟩
    rw [C.incl_face v hp'.1]
    refine Prod.ext rfl ?_
    change C.Φ (incl p).1 (v,w.2) = _
    rw [← h1]
    exact hw

/-- The coordinates `(t,y)` as a function on the manifold. -/
theorem face_inverse : ∃ ψ : Carrier B → Base, ContMDiff A 𝓑 ∞ ψ ∧
    ∀ y ∈ domain s, ψ (C.face v y) = y := by
  let F : ChartPoint → Base := fun z => (z.1,((C.Φ z.1).symm z.2).2)
  have hF : ContDiffOn ℝ ∞ F (Lapse.slab S) :=
    contDiffOn_fst.prodMk (contDiff_snd.comp_contDiffOn C.joint_symm.smooth)
  refine ⟨F ∘ incl,hF.contMDiffOn.comp_contMDiff incl_smooth mem_slab,fun y hy => ?_⟩
  change F (incl (C.face v y)) = y
  rw [C.incl_face v (times_mem hs hy)]
  have h : (C.Φ y.1).symm (C.Φ y.1 (v,y.2)) = (v,y.2) := (C.Φ y.1).symm_apply_apply _
  refine Prod.ext rfl ?_
  exact (Prod.ext_iff.mp h).2

/-- The cylinder of the face at level v over `[0,s]`, for the phase `-U`. -/
def cylinder : Cylinder.Data A (metric B) (clock B) C.u s (-v) where
  dim := (product B).temporal.dimension
  atlas := transitions
  metric := (product B).lorentzian
  orientation := (product B).orientation
  clock := (product B).smooth_clock
  timelike := (product B).temporal.timelike
  future p := by
    have h := (setting B).future p
    rwa [(setting B).e_zero] at h
  phase := C.u_smooth
  optical := C.optical_cylinder
  positive p := by
    rw [C.u_normal]
    exact C.length_pos (mem_slab p)
  time := ⟨hs.1,hs.2.trans B.time.2⟩
  Φ := C.face v
  smooth := C.face_smooth v hs
  extension z hz a ha := C.face_extension v hs hz a ha
  bijective := C.face_bijective v hs
  inverse z _ := by
    obtain ⟨ψ,hψ,h⟩ := C.face_inverse v hs
    exact ⟨univ,isOpen_univ,mem_univ _,ψ,hψ.contMDiffOn,fun y hy _ => h y hy⟩
  over_time z hz := congrArg Prod.fst (C.incl_face v (times_mem hs hz))
  velocity z hz := C.face_velocity v hs hz

end Curvature.Optical.FixedFace.Charts
