import Curvature.Aggregation.SignedPrefix.Face
import Curvature.Optical.AngularGeometry.CurvatureDual
import Curvature.Optical.MassiveShear.ShearRow
import Curvature.Optical.PhaseSlab.Expansion
import Curvature.Optical.PhaseSlab.Signed
import Curvature.Strategy.Provisional.Ordinary.FaceLinks

/-!
# The signed frame of the face data

Definition `st:fm136-4:face-input`, the statements of its proof. Both increasing choices start at
the glued seed. On the open product `U = -u` is a datum of `st:fm098-1:normal-optical-data` with the
same `b`, `N = b∇U`, `L`, `B`, the same screens and the same connection. The curvature
`ρ = R_BLBL/4` of this datum is the one of the phase, and it is the component of
`st:mainresultpres:retained-null:algebra` in every oriented orthonormal screen basis. All fields of
the definition are smooth up to both time faces, jointly with the angle.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Dispersive.Rays (joint_nu)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.AngularGeometry.PositivePhase (joint_rho)
open Optical.FixedFace (chi_field defect_fields kappa_field second_field zeta_field)
open Optical.NormalData (Sign plus minus)
open Optical.PhaseSlab (chiHat signed)
open scoped NormalFoliation

local notation "𝓐" => 𝓘(ℝ,ℝ × Space)

section Phase

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)

/-- The coefficients of item (2) are screen tensors, smooth in the point and the angle up to both
time faces. -/
theorem CutField.screen (F : CutField) : P.ScreenField fun q θ => F.tensor P θ q := by
  cases F
  · exact chi_field P
  · exact zeta_field P
  · exact second_field P
  · exact kappa_field P
  · exact (defect_fields P).1

/-- The curvature `ρ` in an oriented orthonormal frame `(T,N,e₁,e₂)`. It is `R_BLBL/4` in every
such frame. -/
theorem rho_frame {o : Orientation ℝ (ℝ × Space) Slot} {q : ℝ × Space} {θ : Sphere}
    {b : Basis Slot ℝ (ℝ × Space)} (h : P.Frame o q θ b) :
    P.rho q θ = Bel.Null.rho b (D.curv q) := by
  have h1 : Bel.Null.incoming b = P.B q θ := by
    rw [Bel.Null.incoming,h.time,h.normal]
    rfl
  have h2 : Bel.Null.outgoing b = P.L q θ := by
    rw [Bel.Null.outgoing,h.time,h.normal]
    rfl
  rw [Bel.Null.rho,h1,h2,D.value_curv]
  rfl

section Section

variable {K : ℝ} {θ : Sphere} (a : TransportCap.SliceChart D (P.phase θ) K) (hK : 1 ≤ K) {t : ℝ}
    (ht : t ∈ J.carrier) (s : ℝ) (y : TransportCap.Plane)

include ht in
/-- The vectors `∂_y x` are tangent to the section. -/
theorem section_tangent (w : TransportCap.Plane) :
    PhaseSlab.dx P (t,a.x t (s,y)) θ (a.tangent t (s,y) w) = 0 := by
  have hu : ContDiff ℝ ∞ fun x => P.phase θ (t,x) :=
    (PhaseSlab.slice_smooth P (mem_univ θ) ht).contDiff
  have h1 : HasFDerivAt (fun x => P.phase θ (t,x)) (PhaseSlab.dx P (t,a.x t (s,y)) θ)
      (a.x t (s,y)) := by
    have h : PhaseSlab.dx P (t,a.x t (s,y)) θ =
        fderiv ℝ (fun x => P.phase θ (t,x)) (a.x t (s,y)) := by
      change mvfderiv 𝓘(ℝ,Space) (fun x => P.phase θ (t,x)) (a.x t (s,y)) = _
      rw [mvfderiv,mfderiv_eq_fderiv]
      rfl
    rw [h]
    exact (hu.differentiable (by simp) (a.x t (s,y))).hasFDerivAt
  have h2 := h1.comp y (a.tangent_deriv ht s y)
  have h3 : (fun x => P.phase θ (t,x)) ∘ (fun y => a.x t (s,y)) = fun _ => s :=
    funext fun y => a.level t ht (s,y)
  rw [h3] at h2
  exact DFunLike.congr_fun (h2.unique (hasFDerivAt_const s y)) w

/-- The fibre length of the restriction of a tensor to a section is its screen length. -/
theorem section_length {r : ℕ} (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) :
    Tensor.metricNorm ((sectionPlane a hK ht s).riemannian.flat y) (sectionTensor a t s F y) =
      P.size (t,a.x t (s,y)) θ (F (t,a.x t (s,y))) := by
  let Q := sectionPlane a hK ht s
  let e := Bootstrap.Root.frame Q y
  have he : ∀ i j, Q.riemannian.flat y (e i) (e j) = if i = j then 1 else 0 :=
    Bootstrap.Root.ortho Q y
  let E : Bel.Null.Index → ℝ × Space := fun i => ((0:ℝ),a.tangent t (s,y) (e i))
  have hE : P.ScreenPair (t,a.x t (s,y)) θ E := by
    refine ⟨fun i => (P.mem_plane).mpr ⟨?_,?_⟩,fun i j => ?_⟩
    · rw [PhaseSlab.metric_slice,mul_zero,zero_add]
      change D.slice _ (0 : Space) _ = 0
      rw [map_zero,zero_apply]
    · rw [PhaseSlab.metric_slice,PhaseSlab.N_eq,mul_zero,zero_add]
      change D.slice _ (PhaseSlab.normal P _ θ) (a.tangent t (s,y) (e i)) = 0
      rw [PhaseSlab.normal_pair P ht,section_tangent P a ht s y,mul_zero,neg_zero]
    · rw [PhaseSlab.metric_slice,mul_zero,zero_add]
      exact he i j
  rw [Tensor.metricNorm_ortho he,hE.size ht (mem_univ θ),frameLength_eq,EuclideanSpace.norm_eq,
    Fintype.sum_prod_type,Fintype.sum_unique]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun w _ => ?_)
  rw [Real.norm_eq_abs,sq_abs]
  refine congrArg (· ^ 2) ?_
  change Tensor.components e 0 r (sectionTensor a t s F y) (_,w) = _
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply]
  exact sectionTensor_apply a t s F y (e ∘ w)

end Section

variable (θ : Sphere) (hv : D.Vacuum) (hm : D.Maximal) (q : times J × Space)

/-- The curvature `ρ` of the signed datum `U = -u`. -/
theorem signed_rho : (signed P (mem_univ θ) hv hm).rho q = P.rho (slabPoint q) θ := by
  have h1 : (signed P (mem_univ θ) hv hm).L q = P.L (slabPoint q) θ :=
    PhaseSlab.signed_L P (mem_univ θ) hv hm q
  have h2 : (signed P (mem_univ θ) hv hm).B q = P.B (slabPoint q) θ :=
    PhaseSlab.signed_B P (mem_univ θ) hv hm q
  have h3 := D.four_ambient (p := slabPoint q) q.1.2 (P.B (slabPoint q) θ) (P.L (slabPoint q) θ)
    (P.B (slabPoint q) θ) (P.L (slabPoint q) θ)
  change D.ambient.smooth.four q ((signed P (mem_univ θ) hv hm).B q)
    ((signed P (mem_univ θ) hv hm).L q) ((signed P (mem_univ θ) hv hm).B q)
    ((signed P (mem_univ θ) hv hm).L q) / 4 = _
  rw [h1,h2,PositivePhase.rho,← h3,div_eq_inv_mul,one_div]
  rfl

end Phase

namespace SignedPrefix

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- Both increasing choices start at the glued seed, since `-u₊(0,x,-ω) = U₀(x,ω)`. -/
theorem initial_seed (x : Space) (θ : Sphere) :
    (∀ σ : Sign, (increasing X.datum σ).u (0,x,θ) = X.U (x,θ)) ∧
      -X.datum.u plus (0,x,-θ) = X.U (x,θ) := by
  refine ⟨fun σ => increasing_initial X.datum X.initial σ x θ,?_⟩
  exact (increasing_plus X.datum (0,x,θ)).symm.trans (increasing_initial X.datum X.initial plus x θ)

/-- The affine condition of the face data is a condition on the seed. -/
theorem affine_iff (R : ℝ) :
    (∀ (x : Space) (θ : Sphere), R < ‖x‖ → X.phase.u (0,x,θ) = ⟪x,(θ : Space)⟫_ℝ) ↔
      ∀ (x : Space) (θ : Sphere), R < ‖x‖ → X.U (x,θ) = ⟪x,(θ : Space)⟫_ℝ :=
  forall₂_congr fun x θ => by rw [(X.initial_seed x θ).1 X.branch]

/-- The datum `U = -u_ω` of Definition `st:fm098-1:normal-optical-data` on `(0,S) × ℝ³`. -/
def signedDatum (θ : Sphere) : Negative X.datum.slab.ambient (univ : Set (times X.time × Space)) :=
  signed X.phase (mem_univ θ) X.datum.vacuum X.datum.maximal

/-- `U = -u`, `TU = -b⁻¹ < 0`, `g⁻¹(dU,dU) = -(Tu)² + |∇u|² = 0` and `b∇U = N`. Hence the face
`{u = v}` is `{U = -v}`. -/
theorem signedDatum_phase (θ : Sphere) (q : times X.time × Space) :
    let f := X.signedDatum θ
    let x := slabPoint q
    let u := X.phase.phase θ
    f.U q = -X.phase.u (x.1,x.2,θ) ∧ act X.datum.slab.ambient.T f.U q = -(X.b x θ)⁻¹ ∧
      act X.datum.slab.ambient.T f.U q < 0 ∧
      X.datum.slab.ambient.metric q (gradient 𝓐 X.datum.slab.ambient.metric f.U q)
        (gradient 𝓐 X.datum.slab.ambient.metric f.U q) = 0 ∧
      -(X.datum.slab.rate x u) ^ 2 +
        X.datum.slab.slice x (X.datum.slab.grad x u) (X.datum.slab.grad x u) = 0 ∧
      ((0:ℝ),f.b q • f.gradU q) = ((0:ℝ),X.N x θ) := by
  have hx : (slabPoint q).1 ∈ Icc 0 S := interior_subset (slabPoint_interior q)
  have hb : (X.signedDatum θ).b q = X.b (slabPoint q) θ :=
    PhaseSlab.signed_b X.phase (mem_univ θ) X.datum.vacuum X.datum.maximal q
  have hV : (X.signedDatum θ).V q = X.phase.N (slabPoint q) θ :=
    PhaseSlab.signed_V X.phase (mem_univ θ) X.datum.vacuum X.datum.maximal q
  refine ⟨rfl,?_,(X.signedDatum θ).negative q (mem_univ q),(X.signedDatum θ).null q (mem_univ q),
    ?_,((X.signedDatum θ).V_eq (mem_univ q)).symm.trans hV⟩
  · have h1 := (X.signedDatum θ).time_eq (mem_univ q)
    rw [hb] at h1
    rw [← h1,neg_neg]
  · have h1 := X.phase.rate_sq hx (mem_univ θ)
    change X.datum.slab.rate (slabPoint q) (X.phase.phase θ) ^ 2 =
      X.datum.slab.slice (slabPoint q) _ _ at h1
    change -(X.datum.slab.rate (slabPoint q) (X.phase.phase θ)) ^ 2 +
      X.datum.slab.slice (slabPoint q) (X.phase.gradU (slabPoint q) θ)
        (X.phase.gradU (slabPoint q) θ) = 0
    rw [h1]
    exact neg_add_cancel _

/-- The signed datum has the same `b`, `L`, `B`, the same screen projection, the same connection
and the curvature `ρ` of the phase. -/
theorem signedDatum_frame (θ : Sphere) (q : times X.time × Space) :
    let f := X.signedDatum θ
    let x := slabPoint q
    f.b q = X.b x θ ∧ f.L q = X.L x θ ∧ f.B q = X.phase.B x θ ∧
      (∀ Y : ℝ × Space, (f.screen.fibre q).proj Y = X.phase.proj x θ Y) ∧
      (∀ {Y : ℝ × Space → ℝ × Space}, SmoothVector X.time Y → ∀ W : ℝ × Space,
        X.datum.slab.ambient.smooth.vectorDerivative (openField Y) q W =
          X.datum.slab.cov x Y W) ∧
      f.rho q = X.phase.rho x θ :=
  ⟨PhaseSlab.signed_b X.phase (mem_univ θ) X.datum.vacuum X.datum.maximal q,
    PhaseSlab.signed_L X.phase (mem_univ θ) X.datum.vacuum X.datum.maximal q,
    PhaseSlab.signed_B X.phase (mem_univ θ) X.datum.vacuum X.datum.maximal q,
    PhaseSlab.signed_proj X.phase (mem_univ θ) X.datum.vacuum X.datum.maximal q,
    fun hY W => X.datum.slab.open_derivative hY q W,
    signed_rho X.phase θ X.datum.vacuum X.datum.maximal q⟩

/-- The fields of the definition are smooth in the point and the angle, up to both time faces. -/
theorem face_fields : (∀ F : CutField, X.phase.ScreenField fun q θ => F.tensor X.phase θ q) ∧
    X.phase.JointFunction (fun q θ => (X.phase.jet q θ).nu) ∧ X.phase.JointFunction X.tau ∧
    X.phase.JointFunction X.phase.rho ∧
    X.phase.ScreenField (fun q θ => two (chiHat X.phase q θ)) :=
  ⟨fun F => F.screen X.phase,joint_nu,Optical.PhaseSlab.joint_tau X.phase,joint_rho,
    Optical.MassiveShear.chiHat_screen X.phase⟩

end SignedPrefix

end Curvature.Aggregation
