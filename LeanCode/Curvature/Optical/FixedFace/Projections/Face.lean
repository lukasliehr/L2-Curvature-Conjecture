import Curvature.Optical.AngularGeometry.Forms
import Curvature.Optical.FixedFace.Projections.Link

/-!
# The projected blocks of a slice tensor on a fixed face

For `st:fd109-1:projection-derivatives`, in the form used for the energy of the projected fields.
A tensor on `ℝ ⊕ P` along the face restricts to a tensor field of the plane energy, and the
connection of the plane energy is the restriction of the induced derivative `D'`. So the blocks
`R(V,V)`, `R(V,·)` and `R(·,·)` of a smooth slice tensor have derivatives bounded by `|∇^E R|`
and one product `|w||R|` per slot.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Projection

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase (Product)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Sharp.Frame (SlabField Smooth basis)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) {z : Base} {r : ℕ}

local notation "A" => NormalizedPhase.Interval.model
local notation "𝓐" => C.cylinder v hs
local notation "𝓗" => C.plane v hs

theorem size_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : Fin 3 → F)
    (T U : F [×r]→L[ℝ] ℝ) : size e (T + U) ≤ size e T + size e U := DivCurl.arrayNorm_add _ _

/-! ## Section vectors in the source bundle -/

/-- The inclusion of the section vectors in `ℝ ⊕ P`. -/
def lifting (z : Base) : X →L[ℝ] ℝ × ChartSpace :=
  (ContinuousLinearMap.inr ℝ ℝ ChartSpace).comp (slope C v z)

theorem lifting_apply (z : Base) (w : X) : lifting C v z w = (0,slope C v z w) := rfl

include hs in
theorem lifting_smooth : ContDiffOn ℝ ∞ (lifting C v) (domain s) :=
  contDiffOn_const.clm_comp (slope_smooth C v hs)

include hs in
theorem slope_screen (hz : z ∈ domain s) (w : X) :
    B.g (C.faceIn v z) (V B C.U (C.faceIn v z)) (slope C v z w) = 0 := by
  have h : metric B (C.face v z) (Cylinder.N A (metric B) (clock B) C.u (C.face v z))
      ((𝓐).lift z w) = 0 := (𝓐).N_lift hz w
  have h' := (metric_apply B (C.face v z) _ _).symm.trans h
  rw [C.N_cylinder,C.incl_face v (Charts.times_mem hs hz)] at h'
  have hl := C.cylinder_lift v hs hz w
  have h'' : B.metric (C.faceIn v z) (0,V B C.U (C.faceIn v z)) (C.tangent v z w) = 0 :=
    (congrArg (B.metric (C.faceIn v z) (0,V B C.U (C.faceIn v z))) hl).symm.trans h'
  rwa [tangent_eq,Charts.slice_metric] at h''

include hs in
theorem slope_metric (hz : z ∈ domain s) (w w' : X) :
    B.g (C.faceIn v z) (slope C v z w) (slope C v z w') = ((𝓗).P z.1).g z.2 w w' := by
  change _ = (C.sections v hs z.1).g z.2 w w'
  rw [C.sections_eq v hs hz.1]
  exact (C.gamma_apply v z w w').symm

/-- The columns of Gram–Schmidt as an orthonormal screen pair. -/
def screenFrame (z : Base) (i : Fin 2) : ChartSpace := slope C v z ((𝓐).axes z i)

theorem pair_of_basis (hz : z ∈ domain s) {b : Fin 2 → X}
    (hb : ∀ i j, ((𝓗).P z.1).g z.2 (b i) (b j) = if i = j then 1 else 0) :
    ScreenPair (B.g (C.faceIn v z)) (V B C.U (C.faceIn v z)) fun i => slope C v z (b i) where
  normal _ := slope_screen C v hs hz _
  ortho i j := (slope_metric C v hs hz _ _).trans (hb i j)

theorem screenFrame_pair (hz : z ∈ domain s) :
    ScreenPair (B.g (C.faceIn v z)) (V B C.U (C.faceIn v z)) (screenFrame C v hs z) :=
  pair_of_basis C v hs hz (C.plane_axes v hs hz)

include hs in
theorem face_splitting (hz : z ∈ domain s) : Normal (slice B.toFramed (C.faceIn v) (domain s))
    (fun y => B.g (C.faceIn v y)) (fun y => V B C.U (C.faceIn v y)) (domain s) z :=
  splitting C (C.faceIn_maps v hs) ((C.faceIn_on v hs z hz).differentiableWithinAt (by simp))
    (Charts.domain_unique hs z hz) hz

/-! ## Tensor fields of the plane energy -/

/-- The restriction to section vectors of a tensor on `ℝ ⊕ P` along the face. -/
def planeField (G : Base → (ℝ × ChartSpace) [×r]→L[ℝ] ℝ) : SlabField 0 r := fun z =>
  (Tensor.covariantEquiv X r).symm
    ((G z).compContinuousLinearMap fun _ => lifting C v z).toMultilinearMap

theorem form_planeField (G : Base → (ℝ × ChartSpace) [×r]→L[ℝ] ℝ) (z : Base) (w : Fin r → X) :
    form (planeField C v G z) w = G z fun i => lifting C v z (w i) := by
  change Tensor.covariantEquiv X r ((Tensor.covariantEquiv X r).symm _) w = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

variable {G : Base → (ℝ × ChartSpace) [×r]→L[ℝ] ℝ}

include hs in
theorem planeField_smooth (hG : ContDiffOn ℝ ∞ G (domain s)) : Smooth s (planeField C v G) :=
  smooth_iff.mpr fun _ => (eval_smooth hG fun _ =>
    (lifting_smooth C v hs).clm_apply contDiffOn_const).congr fun z _ => form_planeField C v G z _

/-- The connection of the plane energy is the restriction of the induced derivative `D'`. -/
theorem cov_planeField (hG : ContDiffOn ℝ ∞ G (domain s)) (hz : z ∈ domain s) (W : Base)
    (w : Fin r → X) : form ((𝓗).cov (planeField C v G) W z) w =
      induced C (C.faceIn v) (domain s) G z W fun i => lifting C v z (w i) := by
  have hN := face_splitting C v hs hz
  have hl (i : Fin r) : DifferentiableWithinAt ℝ (fun y => lifting C v y (w i)) (domain s) z :=
    ((lifting_smooth C v hs z hz).differentiableWithinAt (by simp)).clm_apply
      (differentiableWithinAt_const _)
  have h₂ := hN.source_rule ((hG z hz).differentiableWithinAt (by simp)) hl
    (fun i y hy => slope_screen C v hs hy (w i)) W
  have hv (i : Fin r) : sourceVec (slice B.toFramed (C.faceIn v) (domain s))
      (fun y => B.g (C.faceIn v y)) (fun y => V B C.U (C.faceIn v y)) (domain s)
        (fun y => lifting C v y (w i)) z W = lifting C v z (vectorCov (𝓗) (fun _ => w i) z W) := by
    rw [sourceVec_eq hN.unique (hl i),lifting_apply,
      slope_vectorCov C v hs hz (differentiableWithinAt_const _)]
    refine Prod.ext ?_ rfl
    change fderivWithin ℝ (fun _ => (0:ℝ)) (domain s) z W = 0
    rw [fderivWithin_const_apply,zero_apply]
  have hu (i : Fin r) : form (planeField C v G z)
      (update (fun j => w j) i (vectorCov (𝓗) (fun _ => w i) z W)) =
        G z (update (fun j => lifting C v z (w j)) i
          (lifting C v z (vectorCov (𝓗) (fun _ => w i) z W))) := by
    rw [form_planeField]
    exact congrArg (G z) (funext fun j => apply_update (fun _ x => lifting C v z x) w i _ j)
  have h₁ : form ((𝓗).cov (planeField C v G) W z) w =
      fderivWithin ℝ (fun y => G y fun i => lifting C v y (w i)) (domain s) z W -
        ∑ i, G z (update (fun j => lifting C v z (w j)) i
          (lifting C v z (vectorCov (𝓗) (fun _ => w i) z W))) := by
    refine (cov_form (H := 𝓗) (planeField_smooth C v hs hG) hz W (Y := fun i _ => w i)
      fun _ => differentiableWithinAt_const _).trans ?_
    refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun i _ => hu i)
    exact congrArg (fun f => fderivWithin ℝ f (domain s) z W)
      (funext fun y => form_planeField C v G y _)
  simp only [hv] at h₂
  rw [h₁,h₂,add_sub_cancel_right]
  rfl

/-- The length of a tensor field is a partial square sum over the frame of `ℝ ⊕ P`. -/
theorem norm_le_size (hz : z ∈ domain s) {U : Tensor X 0 r} {T : (ℝ × ChartSpace) [×r]→L[ℝ] ℝ}
    (h : ∀ w : Fin r → X, form U w = T fun i => lifting C v z (w i)) :
    Tensor.metricNorm ((𝓗).flat z) U ≤ size (lifted (screenFrame C v hs z)) T := by
  refine le_trans (le_of_eq ?_) (size_screen (screenFrame C v hs z) T)
  have hn : 0 ≤ Tensor.metricNorm ((𝓗).flat z) U := Real.sqrt_nonneg _
  have hw (w : Fin r → Fin 2) : form U ((𝓐).axes z ∘ w) =
      T fun i => (0,screenFrame C v hs z (w i)) :=
    (h ((𝓐).axes z ∘ w)).trans
      (congrArg T (funext fun i => lifting_apply C v z ((𝓐).axes z (w i))))
  rw [← Real.sqrt_sq hn,length_basis (H := 𝓗) U (C.plane_axes v hs hz)]
  simp only [hw]

theorem cov_le (hG : ContDiffOn ℝ ∞ G (domain s)) (hz : z ∈ domain s) (W : Base) :
    Tensor.metricNorm ((𝓗).flat z) ((𝓗).cov (planeField C v G) W z) ≤
      size (lifted (screenFrame C v hs z)) (induced C (C.faceIn v) (domain s) G z W) :=
  norm_le_size C v hs hz (cov_planeField C v hs hG hz W)

/-! ## The blocks of a slice tensor -/

section Blocks

variable {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ} {e : Fin 3 → ChartSpace}

/-- The derivative `∇^E_X R` of a slice tensor on the closed slab. -/
def nablaE (B : Lapse.Framed S) (R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ) (z X : ChartPoint) :
    ChartSpace [×r]→L[ℝ] ℝ := ten (slice B id (Lapse.slab S)) (Lapse.slab S) R z X

include hs in
theorem insertion_smooth (hR : ContDiffOn ℝ ∞ R (Lapse.slab S)) :
    ContDiffOn ℝ ∞ (insertion C (C.faceIn v) fun y => R (C.faceIn v y)) (domain s) := by
  have hf := C.faceIn_on v hs
  have hm := C.faceIn_maps v hs
  refine pull_smooth (hR.comp hf hm) ?_
  exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × ChartSpace) ChartSpace
    (.fst ℝ ℝ ChartSpace)).contDiff.comp_contDiffOn (C.V_smooth.smooth.comp hf hm)).add
      contDiffOn_const

/-- The insertion of the isometry J preserves the length. -/
theorem size_insertion (hz : z ∈ domain s) (he : Ortho (B.g (C.faceIn v z)) e)
    (T : ChartSpace [×r]→L[ℝ] ℝ) : size (lifted (screenFrame C v hs z))
      (T.compContinuousLinearMap fun _ => join (V B C.U (C.faceIn v z))) = size e T := by
  have hN := face_splitting C v hs hz
  have hp := screenFrame_pair C v hs hz
  rw [size_frames he (hp.triple (hN.unit z hz) (hN.symm z hz)) (by simp) (hN.symm z hz)]
  refine congrArg DivCurl.arrayNorm (funext fun I => congrArg T (funext fun i => ?_))
  exact join_lifted _ _ _

/-- The length of `w_X` for a direction X of the face. -/
def turnLength (z W : Base) : ℝ := length B (C.faceIn v z)
  (turn C (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) (domain s) z W))

/-- The induced derivative of `J^*R` along the face. -/
theorem induced_le (hR : ContDiffOn ℝ ∞ R (Lapse.slab S)) (hz : z ∈ domain s)
    (he : Ortho (B.g (C.faceIn v z)) e) (W : Base) :
    size (lifted (screenFrame C v hs z)) (induced C (C.faceIn v) (domain s)
        (insertion C (C.faceIn v) fun y => R (C.faceIn v y)) z W) ≤
      size e (nablaE B.toFramed R (C.faceIn v z)
        (fderivWithin ℝ (C.faceIn v) (domain s) z W)) +
          r * (turnLength (s := s) C v z W * size e (R (C.faceIn v z))) := by
  have hm := C.faceIn_maps v hs
  have hd := (C.faceIn_on v hs z hz).differentiableWithinAt (by simp)
  have hu := Charts.domain_unique hs z hz
  have hr := (hR _ (hm hz)).differentiableWithinAt (by simp)
  have h := projection_bound C hm hd hu hz (screenFrame_pair C v hs hz) he
    (R := fun y => R (C.faceIn v y)) (hr.comp z hd hm) W
  have ht := ten_along (B := B.toFramed) hr hm hd hu hz W
  have ha : induced C (C.faceIn v) (domain s)
      (insertion C (C.faceIn v) fun y => R (C.faceIn v y)) z W =
        (ten (slice B.toFramed (C.faceIn v) (domain s)) (domain s) (fun y => R (C.faceIn v y)) z
          W).compContinuousLinearMap (fun _ => join (V B C.U (C.faceIn v z))) +
            mismatch C (C.faceIn v) (domain s) (fun y => R (C.faceIn v y)) z W :=
    (add_sub_cancel _ _).symm
  rw [ha]
  refine (size_add _ _ _).trans ?_
  rw [size_insertion C v hs hz he,ht]
  exact add_le_add le_rfl h

/-- The first slot at V. -/
def row (G : Base → (ℝ × ChartSpace) [×r+1]→L[ℝ] ℝ) : Base → (ℝ × ChartSpace) [×r]→L[ℝ] ℝ :=
  fun y => (G y).curryLeft (1,0)

theorem row_smooth {G : Base → (ℝ × ChartSpace) [×r+1]→L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G (domain s)) : ContDiffOn ℝ ∞ (row G) (domain s) :=
  ((ContinuousLinearMap.apply ℝ ((ℝ × ChartSpace) [×r]→L[ℝ] ℝ) ((1:ℝ),(0:ChartSpace))).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => ℝ × ChartSpace)
      ℝ).toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp_contDiffOn hG

/-- The derivative of a row is a row of the derivative, so it is not longer. -/
theorem row_le {G : Base → (ℝ × ChartSpace) [×r+1]→L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G (domain s)) (hz : z ∈ domain s) (W : Base) :
    size (lifted (screenFrame C v hs z)) (induced C (C.faceIn v) (domain s) (row G) z W) ≤
      size (lifted (screenFrame C v hs z)) (induced C (C.faceIn v) (domain s) G z W) := by
  have h := (face_splitting C v hs hz).source_row
    ((hG z hz).differentiableWithinAt (by simp)) W
  change size _ (sourceTen _ _ _ _ (fun y => (G y).curryLeft (1,0)) z W) ≤ _
  rw [h]
  exact size_row _ _

end Blocks

/-! ## Covectors and bilinear forms -/

section Fields

variable (a : ChartPoint → ChartSpace →L[ℝ] ℝ) (Q : ChartPoint → Form ChartSpace)

/-- The block `a_V`. -/
def normalOne : SlabField 0 0 := scalar fun z => a (C.faceIn v z) (V B C.U (C.faceIn v z))

/-- The block `a_P`. -/
def screenOne : SlabField 0 1 := covector fun z => (a (C.faceIn v z)).comp (slope C v z)

/-- The block `Q(V,V)`. -/
def normalTwo : SlabField 0 0 := scalar fun z =>
  Q (C.faceIn v z) (V B C.U (C.faceIn v z)) (V B C.U (C.faceIn v z))

/-- The block `Q(V,·)`. -/
def mixedTwo : SlabField 0 1 := covector fun z =>
  (Q (C.faceIn v z) (V B C.U (C.faceIn v z))).comp (slope C v z)

/-- The block `Q(·,·)` on the screen. -/
def screenTwo : SlabField 0 2 := bilinear fun z => pullForm (slope C v z) (Q (C.faceIn v z))

variable {a Q}

private theorem join_lifting (z : Base) (w : X) :
    join (V B C.U (C.faceIn v z)) (lifting C v z w) = slope C v z w := by
  rw [lifting_apply,join_apply,zero_smul,zero_add]

private theorem join_unit (z : Base) :
    join (V B C.U (C.faceIn v z)) (1,0) = V B C.U (C.faceIn v z) := by
  rw [join_apply,one_smul,add_zero]

theorem normalOne_eq : normalOne C v a =
    planeField C v (row (insertion C (C.faceIn v) fun y => one (a (C.faceIn v y)))) :=
  funext fun z => form_ext fun w => by
    rw [normalOne,form_scalar,form_planeField]
    exact (congrArg (a (C.faceIn v z)) (join_unit C v z)).symm

theorem screenOne_eq : screenOne C v a =
    planeField C v (insertion C (C.faceIn v) fun y => one (a (C.faceIn v y))) :=
  funext fun z => form_ext fun w => by
    rw [screenOne,form_covector,form_planeField]
    exact (congrArg (a (C.faceIn v z)) (join_lifting C v z _)).symm

theorem normalTwo_eq : normalTwo C v Q =
    planeField C v (row (row (insertion C (C.faceIn v) fun y => two (Q (C.faceIn v y))))) :=
  funext fun z => form_ext fun w => by
    rw [normalTwo,form_scalar,form_planeField]
    exact (congrArg₂ (fun x y => Q (C.faceIn v z) x y) (join_unit C v z) (join_unit C v z)).symm

theorem mixedTwo_eq : mixedTwo C v Q =
    planeField C v (row (insertion C (C.faceIn v) fun y => two (Q (C.faceIn v y)))) :=
  funext fun z => form_ext fun w => by
    rw [mixedTwo,form_covector,form_planeField]
    exact (congrArg₂ (fun x y => Q (C.faceIn v z) x y) (join_unit C v z)
      (join_lifting C v z _)).symm

theorem screenTwo_eq : screenTwo C v Q =
    planeField C v (insertion C (C.faceIn v) fun y => two (Q (C.faceIn v y))) :=
  funext fun z => form_ext fun w => by
    rw [screenTwo,form_bilinear,form_planeField]
    exact (congrArg₂ (fun x y => Q (C.faceIn v z) x y) (join_lifting C v z _)
      (join_lifting C v z _)).symm

theorem one_smooth (ha : ContDiffOn ℝ ∞ a (Lapse.slab S)) :
    ContDiffOn ℝ ∞ (fun z => one (a z)) (Lapse.slab S) :=
  (one (V := ChartSpace)).contDiff.comp_contDiffOn ha

theorem two_smooth (hQ : ContDiffOn ℝ ∞ Q (Lapse.slab S)) :
    ContDiffOn ℝ ∞ (fun z => two (Q z)) (Lapse.slab S) :=
  (two (V := ChartSpace)).contDiff.comp_contDiffOn hQ

variable {e : Fin 3 → ChartSpace}

/-- The derivatives of the two blocks of a smooth slice covector. -/
theorem one_blocks (ha : ContDiffOn ℝ ∞ a (Lapse.slab S)) (hz : z ∈ domain s)
    (he : Ortho (B.g (C.faceIn v z)) e) (W : Base) :
    let M := size e (nablaE B.toFramed (fun z => one (a z)) (C.faceIn v z)
      (fderivWithin ℝ (C.faceIn v) (domain s) z W)) +
        turnLength (s := s) C v z W * size e (one (a (C.faceIn v z)))
    Tensor.metricNorm ((𝓗).flat z) ((𝓗).cov (normalOne C v a) W z) ≤ M ∧
      Tensor.metricNorm ((𝓗).flat z) ((𝓗).cov (screenOne C v a) W z) ≤ M := by
  have hs' := insertion_smooth C v hs (R := fun z => one (a z)) (one_smooth ha)
  have h := induced_le C v hs (R := fun z => one (a z)) (one_smooth ha) hz he W
  rw [Nat.cast_one,one_mul] at h
  refine ⟨?_,?_⟩
  · rw [normalOne_eq]
    exact (cov_le C v hs (row_smooth hs') hz W).trans ((row_le C v hs hs' hz W).trans h)
  · rw [screenOne_eq]
    exact (cov_le C v hs hs' hz W).trans h

/-- The derivatives of the three blocks of a smooth bilinear form on the slices. -/
theorem two_blocks (hQ : ContDiffOn ℝ ∞ Q (Lapse.slab S)) (hz : z ∈ domain s)
    (he : Ortho (B.g (C.faceIn v z)) e) (W : Base) :
    let M := size e (nablaE B.toFramed (fun z => two (Q z)) (C.faceIn v z)
      (fderivWithin ℝ (C.faceIn v) (domain s) z W)) +
        2 * (turnLength (s := s) C v z W * size e (two (Q (C.faceIn v z))))
    Tensor.metricNorm ((𝓗).flat z) ((𝓗).cov (normalTwo C v Q) W z) ≤ M ∧
      Tensor.metricNorm ((𝓗).flat z) ((𝓗).cov (mixedTwo C v Q) W z) ≤ M ∧
        Tensor.metricNorm ((𝓗).flat z) ((𝓗).cov (screenTwo C v Q) W z) ≤ M := by
  have hs' := insertion_smooth C v hs (R := fun z => two (Q z)) (two_smooth hQ)
  have h := induced_le C v hs (R := fun z => two (Q z)) (two_smooth hQ) hz he W
  rw [Nat.cast_ofNat] at h
  refine ⟨?_,?_,?_⟩
  · rw [normalTwo_eq]
    exact (cov_le C v hs (row_smooth (row_smooth hs')) hz W).trans
      ((row_le C v hs (row_smooth hs') hz W).trans ((row_le C v hs hs' hz W).trans h))
  · rw [mixedTwo_eq]
    exact (cov_le C v hs (row_smooth hs') hz W).trans ((row_le C v hs hs' hz W).trans h)
  · rw [screenTwo_eq]
    exact (cov_le C v hs hs' hz W).trans h

end Fields
end Curvature.Optical.FixedFace.Projection
