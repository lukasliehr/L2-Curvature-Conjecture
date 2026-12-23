import Curvature.Geometry.Current.OneForm
import Curvature.Optical.Cylinder.Transfer
import Curvature.Optical.FixedFace.Current.Divergence

/-!
# The current of a slice form on the closed cylinder

For `st:fd109-1:cutoff-flux` and `st:fd109-1:cylinder-energy`. The adapted frame of the cylinder
is smooth and orthonormal up to both caps, and the slice bundle has the coefficients of its
connection in the image frame. In these frames the current of `st:ordinary:current` for a slice
form W, with the face isometry, is the current of the entries of W.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)
open FixedFace (FaceFrame along firstArray currentArray)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base}

local notation "D" => domain s

set_option backward.isDefEq.respectTransparency false

/-- The adapted frame of the cylinder as three fields. -/
def field (i : Fin 3) (z : Base) : Base := A.frame z i

/-- The adapted frame is a smooth orthonormal frame up to both caps. -/
theorem faceFrame : FaceFrame A.h D A.field where
  unique _ hz := A.unique hz
  dense z hz := by
    rw [domain,ClosedData.cylinder,interior_prod_eq,closure_prod_eq,
      closure_interior_Icc A.time.1.ne,interior_univ,closure_univ]
    exact hz
  metric := ⟨A.h_smooth,fun z _ => A.h_symm z,fun _ hz => A.h_pos hz⟩
  smooth := A.frame_smooth
  ortho _ hz := A.frame_ortho hz
  dim := by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]

/-- The coefficients `⟨∇^E_{e_i} u_j, u_l⟩` of the slice connection. -/
def coefficient (i l j : Fin 3) (z : Base) : ℝ := A.omega z (A.field i z) j l

theorem coefficient_smooth (i l j : Fin 3) : ContDiffOn ℝ ∞ (A.coefficient i l j) D :=
  A.omega_smooth (A.frame_smooth i) j l

theorem coefficient_skew (hz : z ∈ D) (i l j : Fin 3) :
    A.coefficient i l j z = -A.coefficient i j l z := A.omega_skew hz _ j l

/-- The derivative of a frame section in the frame. -/
theorem nabla_expand (hz : z ∈ D) (V : Base) (j : Fin 3) : A.nablaE (A.spatialFrame j) z V =
    ∑ l, A.omega z V j l • A.spatialFrame l z :=
  A.spatial_sum hz (A.nablaE_spatial _ _ _)

section Forms

variable {A} {W : A.SliceForm} (hW : A.SmoothForm W)
include hW

theorem SmoothForm.entry_deriv (hz : z ∈ D) (V : Base) (j a : Fin 3) :
    A.nablaForm W z V (A.spatialFrame j z) (A.spatialFrame a z) =
      fderivWithin ℝ (A.formEntry W j a) D z V - (∑ l, A.omega z V j l * A.formEntry W l a z) -
        ∑ l, A.omega z V a l * A.formEntry W j l z := by
  rw [← hW.slot (A.regular_spatialFrame j) (A.spatialFrame_spatial j) (A.regular_spatialFrame a)
    (A.spatialFrame_spatial a) hz,slotDerivative,A.nabla_expand hz,A.nabla_expand hz]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  rfl

/-- The derivative array of the entries is the covariant derivative of the form. -/
theorem SmoothForm.first_array (hz : z ∈ D) (i j a : Fin 3) :
    firstArray D A.field A.coefficient (A.formEntry W) i j a z =
      A.nablaForm W z (A.frame z i) (A.spatialFrame j z) (A.spatialFrame a z) :=
  (hW.entry_deriv hz _ j a).symm

end Forms

/-- The current `J_F(X) = ∑_j ⟨F u_j, (∇^E_{e_j} F)(IX)⟩ - ⟨F(IX), ∑_j (∇^E_{e_j} F) u_j⟩` of the
slice endomorphism F dual to W, with the face isometry I and `u_j = I e_j`. -/
def current (W : A.SliceForm) (z X : Base) : ℝ :=
  ∑ j, ∑ a, (W z (A.spatialFrame j z) (A.spatialFrame a z) *
      A.nablaForm W z (A.frame z j) (A.identify z X) (A.spatialFrame a z) -
    W z (A.identify z X) (A.spatialFrame a z) *
      A.nablaForm W z (A.frame z j) (A.spatialFrame j z) (A.spatialFrame a z))

section OneForm

theorem nablaForm_linear (hz : z ∈ D) (W : A.SliceForm) (c : ℝ) (V V' : Base)
    (Y Z : TangentSpace I (A.Φ z)) : A.nablaForm W z (c • V + V') Y Z =
      c * A.nablaForm W z V Y Z + A.nablaForm W z V' Y Z := by
  simp only [nablaForm_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [slotDerivative,A.nablaE_linear hz,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

/-- The fibre map F dual to a slice form, in the image frame. -/
def fibreMap (W : A.SliceForm) (z : Base) :
    TangentSpace I (A.Φ z) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun Y := WithLp.toLp 2 fun a => W z Y (A.spatialFrame a z)
  map_add' Y Z := by ext a; simp
  map_smul' c Y := by ext a; simp

/-- The covariant differential of the fibre map, in the image frame. -/
def fibreDerivative (hz : z ∈ D) (W : A.SliceForm) :
    Base →ₗ[ℝ] TangentSpace I (A.Φ z) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mk₂ ℝ (fun V Y => WithLp.toLp 2 fun a => A.nablaForm W z V Y (A.spatialFrame a z))
    (fun V V' Y => by
      ext a
      have h := A.nablaForm_linear hz W 1 V V' Y (A.spatialFrame a z)
      rwa [one_smul,one_mul] at h)
    (fun c V Y => by
      ext a
      have h₀ := A.nablaForm_linear hz W 1 0 0 Y (A.spatialFrame a z)
      have h := A.nablaForm_linear hz W c V 0 Y (A.spatialFrame a z)
      rw [one_smul,one_mul,add_zero,left_eq_add] at h₀
      rwa [h₀,add_zero,add_zero] at h)
    (fun V Y Z => by ext a; simp)
    (fun c V Y => by ext a; simp)

/-- The current is the one-form of `st:ordinary:current` for the bundle map F, its covariant
differential and the face isometry. -/
theorem current_oneForm (hz : z ∈ D) (W : A.SliceForm) (X : Base) : A.current W z X =
    Current.oneForm (A.frameBasis hz) (A.identifyL z).toLinearMap (A.fibreMap W z)
      (A.fibreDerivative hz W) X := by
  have h (Y Z : TangentSpace I (A.Φ z)) (V : Base) :
      ⟪A.fibreMap W z Y,A.fibreDerivative hz W V Z⟫ = ∑ a, W z Y (A.spatialFrame a z) *
        A.nablaForm W z V Z (A.spatialFrame a z) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact mul_comm (A.nablaForm W z V Z (A.spatialFrame a z)) (W z Y (A.spatialFrame a z))
  change _ = ∑ j, (⟪A.fibreMap W z (A.identify z (A.frameBasis hz j)),
      A.fibreDerivative hz W (A.frameBasis hz j) (A.identify z X)⟫ -
    ⟪A.fibreMap W z (A.identify z X),A.fibreDerivative hz W (A.frameBasis hz j)
      (A.identify z (A.frameBasis hz j))⟫)
  simp only [h,A.frameBasis_apply hz,← Finset.sum_sub_distrib]
  rfl

end OneForm

variable {A}

theorem SmoothForm.current_array {W : A.SliceForm} (hW : A.SmoothForm W) (hz : z ∈ D)
    (i : Fin 3) : A.current W z (A.frame z i) =
      currentArray D A.field A.coefficient (A.formEntry W) i z := by
  rw [currentArray]
  simp only [hW.first_array hz]
  rfl

theorem SmoothForm.smul {W : A.SliceForm} (hW : A.SmoothForm W) {m : Base → ℝ}
    (hm : ContDiffOn ℝ ∞ m D) : A.SmoothForm fun y => m y • W y := fun i j => hm.mul (hW i j)

/-- The current is quadratic in scalar factors, without derivatives of the factor. -/
theorem SmoothForm.current_smul {W : A.SliceForm} (hW : A.SmoothForm W) {m : Base → ℝ}
    (hm : ContDiffOn ℝ ∞ m D) (hz : z ∈ D) (i : Fin 3) :
    A.current (fun y => m y • W y) z (A.frame z i) = m z ^ 2 * A.current W z (A.frame z i) := by
  rw [(hW.smul hm).current_array hz,hW.current_array hz]
  exact A.faceFrame.current_mul hm hW hz i

theorem SmoothForm.current_smooth {W : A.SliceForm} (hW : A.SmoothForm W) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => A.current W z (A.frame z i)) D :=
  (A.faceFrame.currentArray_smooth A.coefficient_smooth hW i).congr fun _ hz =>
    hW.current_array hz i

section Second

variable (A)

/-- The second fundamental form on the slice bundle. -/
def kForm : A.SliceForm := fun z =>
  -(g (A.Φ z)).comp (A.metric.vectorDerivative A.T (A.Φ z))

theorem kForm_apply (z : Base) (Y Z : TangentSpace I (A.Φ z)) :
    A.kForm z Y Z = A.k (A.Φ z) Y Z := rfl

theorem kForm_entry (i j : Fin 3) (z : Base) : A.formEntry A.kForm i j z = A.kEntries z (i,j) := rfl

variable {A}

theorem kForm_pair (C : Connection.Setting I g t) {F G : A.Section} (hF : A.Regular F)
    (hG : A.Regular G) : ContDiffOn ℝ ∞ (fun y => A.kForm y (F y) (G y)) D := by
  let W (a : Fin 4) (q : M) := A.metric.vectorDerivative A.T q (C.e a q)
  have hW (a) : SmoothField I (W a) :=
    A.metric.smooth_vectorDerivative A.atlas (C.smooth a) A.T_smooth
  have h : ContDiffOn ℝ ∞ (fun y => -∑ a, coeff C F a y *
      g (A.Φ y) (A.restrict (W a) y) (G y)) D :=
    (ContDiffOn.sum fun a _ => (coeff_smooth C hF a).mul
      ((A.regular_restrict (hW a)).pair hG)).neg
  refine h.congr fun y _ => ?_
  change -g (A.Φ y) (A.metric.vectorDerivative A.T (A.Φ y) (F y)) (G y) = _
  conv_lhs => rw [coeff_sum C F y]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  rfl

theorem kForm_smooth (C : Connection.Setting I g t) : A.SmoothForm A.kForm := fun i j =>
  kForm_pair C (A.regular_spatialFrame i) (A.regular_spatialFrame j)

end Second

/-- A trace over the slice does not depend on the orthonormal frame. -/
theorem frame_trace (C : Connection.Setting I g t) (hz : z ∈ D) {V : Type*} [AddCommGroup V]
    [Module ℝ V] (L : TangentSpace I (A.Φ z) →ₗ[ℝ] TangentSpace I (A.Φ z) →ₗ[ℝ] V) :
    ∑ i, L (A.spatialFrame i z) (A.spatialFrame i z) =
      ∑ i : Fin 3, L (C.e i.succ (A.Φ z)) (C.e i.succ (A.Φ z)) := by
  have h := C.normal_frame_trace (A.Φ z) L (A.nullBasis_frame hz) (A.nullBasis_apply hz 0)
  simp only [A.nullBasis_apply hz] at h
  rw [← h,Fin.sum_univ_three,Fin.sum_univ_three]
  change _ = L (A.spatialFrame 1 z) (A.spatialFrame 1 z) +
    L (A.spatialFrame 2 z) (A.spatialFrame 2 z) + L (A.spatialFrame 0 z) (A.spatialFrame 0 z)
  abel

/-- In the direction of the generator the summand of the generator cancels. The rest only uses the
derivative along the screen, so it is a trace over any orthonormal frame of the slice. -/
theorem current_normal (C : Connection.Setting I g t) (hz : z ∈ D) (W : A.SliceForm)
    (P : TangentSpace I (A.Φ z) →ₗ[ℝ] TangentSpace I (A.Φ z) →ₗ[ℝ] TangentSpace I (A.Φ z) →ₗ[ℝ] ℝ)
    (hP : ∀ (i : Fin 2) (Y Z : TangentSpace I (A.Φ z)), g (A.Φ z) (A.T (A.Φ z)) Y = 0 →
      g (A.Φ z) (A.T (A.Φ z)) Z = 0 →
        A.nablaForm W z (A.frame z i.succ) Y Z = P (A.spatialFrame i.succ z) Y Z) :
    A.current W z (A.frame z 0) = ∑ j : Fin 3, ∑ a : Fin 3,
      (W z (C.e j.succ (A.Φ z)) (C.e a.succ (A.Φ z)) *
          P (C.e j.succ (A.Φ z)) (A.spatialFrame 0 z) (C.e a.succ (A.Φ z)) -
        W z (A.spatialFrame 0 z) (C.e a.succ (A.Φ z)) *
          P (C.e j.succ (A.Φ z)) (C.e j.succ (A.Φ z)) (C.e a.succ (A.Φ z))) := by
  have hs (i) := A.spatialFrame_spatial i z hz
  let L (x y : TangentSpace I (A.Φ z)) :
      TangentSpace I (A.Φ z) →ₗ[ℝ] TangentSpace I (A.Φ z) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun Y Z => W z x Y * P y (A.spatialFrame 0 z) Z -
        W z (A.spatialFrame 0 z) Y * P x y Z)
      (fun Y Y' Z => by simp only [map_add]; ring)
      (fun c Y Z => by simp only [map_smul,smul_eq_mul]; ring)
      (fun Y Z Z' => by simp only [map_add]; ring)
      (fun c Y Z => by simp only [map_smul,smul_eq_mul]; ring)
  have hL (x y Y Z : TangentSpace I (A.Φ z)) : L x y Y Z = W z x Y * P y (A.spatialFrame 0 z) Z -
      W z (A.spatialFrame 0 z) Y * P x y Z := rfl
  let T : TangentSpace I (A.Φ z) →ₗ[ℝ] TangentSpace I (A.Φ z) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y => ∑ a : Fin 3, L x y (C.e a.succ (A.Φ z)) (C.e a.succ (A.Φ z)))
      (fun x x' y => by
        simp only [hL,map_add,LinearMap.add_apply,add_apply,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring)
      (fun c x y => by
        simp only [hL,map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
      (fun x y y' => by
        simp only [hL,map_add,LinearMap.add_apply,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring)
      (fun c x y => by
        simp only [hL,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
  have h₁ : A.current W z (A.frame z 0) =
      ∑ j, ∑ a, L (A.spatialFrame j z) (A.spatialFrame j z) (A.spatialFrame a z)
        (A.spatialFrame a z) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Fin.cases ?_ (fun i => Finset.sum_congr rfl fun a _ => ?_) j
    · refine (Finset.sum_eq_zero fun a _ => ?_).trans (Finset.sum_eq_zero fun a _ => ?_).symm
      · exact sub_self _
      · exact sub_self _
    · have h₀ : A.identify z (A.frame z 0) = A.spatialFrame 0 z := rfl
      rw [h₀,hP i _ _ (hs 0) (hs a),hP i _ _ (hs _) (hs a)]
      rfl
  rw [h₁]
  have h₂ (j : Fin 3) := frame_trace C hz (L (A.spatialFrame j z) (A.spatialFrame j z))
  simp only [h₂]
  exact frame_trace C hz T

end Curvature.Optical.Cylinder.Data
