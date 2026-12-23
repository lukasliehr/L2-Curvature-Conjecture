import Curvature.Optical.Buffer.Assembly.Record
import Curvature.Optical.InitialCap.Slab.JetInput

/-!
# The angular cap bounds at size zero

`st:a19-angular-heat:setting`. The increasing phase of the broad record is `u₋` on the closed slab,
so its geometric fields at time zero are those of the cap seed. If the actual size of the cap is
zero, the pair is Euclidean and the seed is `x·ω`. Then `b₀ = 1`, `N₀ = -ω` and `χ(0) = ζ(0) = 0` at
every angle. The angular derivatives of the constant fields vanish and `d_ωN₀[e] = -e`, so the two
sides of the angular cap bounds are one and zero on every section.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer.FaceRecord

open Angular (ChartPlane Space Sphere planeAt)
open AngularGeometry (PositivePhase)
open BoundaryOptics (JetInput)
open FixedFace (FaceDirection)
open RicciCoordinates (field form_apply)
open Initial.StripSelection (Frame)
open InitialCap (Slice)
open NormalData (minus)
open NormalizedPhase (AngularBasis)
open Sharp (X)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A} {P : FaceChoices p} {S h η : ℝ} (D : FaceRecord P S h η)

/-- The increasing phase `-U` of the broad record at the sign of `u₋` is `u₋` on the slab. -/
theorem same : SamePhase (D.broad.sphere minus) D.buffer.phase where
  slab := D.product
  phase t ht x θ := by
    have h₁ := (D.phases t ht x θ).1
    change -(minus.val * D.broad.u minus (t,x,θ)) = D.buffer.u (t,x,θ)
    rw [← h₁]
    exact (congrArg Neg.neg (neg_one_mul _)).trans (neg_neg _)

/-- The buffer phase in one direction as an input of the cap estimates. -/
theorem jetInput (w : Sphere) : JetInput D.buffer.phase w (D.evolution.input w) where
  times := rfl
  lapse _ _ := rfl
  metric _ _ := rfl
  phase _ _ := rfl

include D in
theorem initial_mem (x : Space) : ((0,x) : ℝ × Space) ∈ BoundaryOptics.slab S :=
  ClosedData.mem D.zero_mem

/-- At size zero the slice of the cap is Euclidean with the seed `x·ω`. -/
theorem initial_affine (hz : D.capSizeValue = 0) : D.initial.Affine :=
  InitialCap.slice_affine P.seed D.buffer.cap D.buffer.cap_size Frame.standard hz _ _

/-- The fields at time zero for a cap of size zero, at every angle. -/
theorem zero_fields (hz : D.capSizeValue = 0) (x : Space) (w : Sphere) :
    Dx D.initial.u w x = innerSL ℝ w.val ∧ D.buffer.phase.b (0,x) w = 1 ∧
      D.buffer.phase.N (0,x) w = ((0:ℝ),-w.val) ∧
      (D.buffer.phase.jet (0,x) w).chi = 0 ∧ (D.buffer.phase.jet (0,x) w).zeta = 0 := by
  have ha := D.initial_affine hz
  have hm := D.initial_mem x
  have H := D.jetInput w
  have hf := D.evolution_fields
  have hk : field D.initial.k x = 0 := by
    ext v z
    rw [field,ha.k]
    simp [form_apply]
  have hb : (D.evolution.input w).b (0,x) = 1 :=
    (congrFun (congrFun (congrArg InitialCap.Arrays.b hf) w) x).trans (ha.lapses w x).1
  have hN : (D.evolution.input w).N (0,x) = -w.val :=
    (congrFun (congrFun (congrArg InitialCap.Arrays.N hf) w) x).trans (ha.normals w x).1
  have hχ : (D.evolution.input w).chi (0,x) = 0 := by
    refine (congrFun (congrFun (congrArg InitialCap.Arrays.chi hf) w) x).trans ?_
    change D.initial.chi w x = 0
    ext v z
    rw [Slice.chi,ha.theta_zero (D.initial.regular fun x z => D.seed_regular z x),hk]
    simp [InitialCap.pull]
  have hζ : D.evolution.fields.zeta w x = 0 := by
    refine (congrFun (congrFun (congrArg InitialCap.Arrays.zeta hf) w) x).trans ?_
    change D.initial.zeta w x = 0
    have h₁ : (fun y => Real.log (D.initial.b w y)) = fun _ => Real.log 1 :=
      funext fun y => congrArg Real.log (ha.lapses w y).1
    ext v
    rw [Slice.zeta,Slice.kappa,hk,Slice.dlogb,Slice.dP,h₁,fderiv_fun_const]
    simp
  refine ⟨(ha.covector w x).1,(H.b hm).trans hb,(H.N hm).trans (congrArg (Prod.mk 0) hN),?_,?_⟩
  · refine ContinuousLinearMap.ext fun Y => ContinuousLinearMap.ext fun Z => ?_
    rw [H.chi hm,hχ]
    rfl
  · refine ContinuousLinearMap.ext fun Y => ?_
    rw [H.zeta hm]
    exact congrArg (fun α : Space →L[ℝ] ℝ => α Y.2) hζ

omit D in
theorem angular_constant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sphere → F}
    {v : F} (hf : ∀ ν, f ν = v) (w : Sphere) (ϑ : TangentSpace 𝓘(ℝ,ChartPlane) w) :
    AngularGeometry.angular ChartPlane f w ϑ = 0 := by
  rw [show f = fun _ => v from funext hf,AngularGeometry.angular,mfderiv_const]
  rfl

/-- The angular derivatives at fixed initial points for a cap of size zero. -/
theorem zero_turns (hz : D.capSizeValue = 0) (x : Space) (w : Sphere) (e : planeAt w) :
    D.buffer.phase.bdot (0,x) w (AngularGeometry.direction w e) = 0 ∧
      D.buffer.phase.W (0,x) w (AngularGeometry.direction w e) = ((0:ℝ),-e.val) ∧
      D.buffer.phase.dchi (0,x) w (AngularGeometry.direction w e) = 0 ∧
      D.buffer.phase.dzeta (0,x) w (AngularGeometry.direction w e) = 0 := by
  refine ⟨angular_constant (fun ν => (D.zero_fields hz x ν).2.1) w _,?_,?_,?_⟩
  · have hN : D.buffer.phase.N (0,x) = fun ν : Sphere =>
        (-ContinuousLinearMap.inr ℝ ℝ Space) ν.val := funext fun ν => by
      rw [(D.zero_fields hz x ν).2.2.1]
      exact Prod.ext neg_zero.symm rfl
    have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ (fun ν : Sphere => ν.val) w :=
      contMDiff_coe_sphere w
    rw [PositivePhase.W,AngularGeometry.angular_direction,hN]
    refine (PhaseSlab.angularD_clm (-ContinuousLinearMap.inr ℝ ℝ Space) hs e).trans ?_
    rw [PhaseSlab.angularD_radial hs,Initial.SmoothProfile.angular_id]
    exact Prod.ext neg_zero rfl
  · have h₀ : (fun ν => AngularGeometry.pull (D.buffer.phase.proj (0,x) ν)
        (AngularGeometry.two (D.buffer.phase.jet (0,x) ν).chi)) = fun _ => 0 := funext fun ν => by
      rw [(D.zero_fields hz x ν).2.2.2.1,map_zero]
      rfl
    rw [PositivePhase.dchi,PositivePhase.dang₂,PositivePhase.dang,angular_constant (congrFun h₀)]
    exact map_zero AngularGeometry.untwo
  · have h₀ : (fun ν => AngularGeometry.pull (D.buffer.phase.proj (0,x) ν)
        (AngularGeometry.one (D.buffer.phase.jet (0,x) ν).zeta)) = fun _ => 0 := funext fun ν => by
      rw [(D.zero_fields hz x ν).2.2.2.2,map_zero]
      rfl
    rw [PositivePhase.dzeta,PositivePhase.dang₁,PositivePhase.dang,angular_constant (congrFun h₀)]
    exact map_zero AngularGeometry.unone

section Direction

variable (θ : Sphere) (z : ℝ) (a : AngularBasis θ) (e : planeAt θ) (he : ‖e‖ = 1)

/-- The magnitudes of the angular derivatives on the initial section of a cap of size zero. -/
theorem zero_lengths (hz : D.capSizeValue = 0) (y : X) :
    let I := D.direction θ z a e he
    I.length .W (I.point (0,y)) = 1 ∧ I.length .p (I.point (0,y)) = 0 ∧
      I.length .C (I.point (0,y)) = 0 ∧ I.length .Z (I.point (0,y)) = 0 := by
  intro I
  have H : SamePhase I.wave D.buffer.phase := D.same
  obtain ⟨x,hx⟩ : ∃ x : Space, I.point (0,y) = (0,x) := ⟨_,rfl⟩
  rw [hx]
  have h₀ : (0:ℝ) ∈ Icc 0 S := D.zero_mem
  obtain ⟨h₁,h₂,h₃,h₄⟩ := D.zero_turns hz x θ e
  have hW : I.W (0,x) = ((0:ℝ),-e.val) := (H.W (p := ((0:ℝ),x)) h₀ θ _).trans h₂
  have hp : I.p (0,x) = 0 := (H.bdot (p := ((0:ℝ),x)) h₀ θ _).trans h₁
  have hC : I.C (0,x) = 0 := (H.dchi (p := ((0:ℝ),x)) h₀ θ _).trans h₃
  have hZ : I.Z (0,x) = 0 := (H.dzeta (p := ((0:ℝ),x)) h₀ θ _).trans h₄
  have hs {r : ℕ} : I.wave.size (0,x) I.θ (0 : (ℝ × Space) [×r]→L[ℝ] ℝ) = 0 := by
    have h := I.wave.size_smul (p := (0,x)) (θ := I.θ) 0 (0 : (ℝ × Space) [×r]→L[ℝ] ℝ)
    rwa [zero_smul,abs_zero,zero_mul] at h
  refine ⟨?_,?_,?_,?_⟩
  · have hg : I.slab.product.metric (0,x) = D.buffer.slab.metric (0,x) :=
      D.product.metric (p := ((0:ℝ),x)) h₀
    have hm : D.buffer.slab.metric (0,x) ((0:ℝ),-e.val) ((0:ℝ),-e.val) = 1 := by
      rw [PhaseSlab.metric_slice,D.slice_zero x]
      have h1 : D.buffer.cap.h = fun _ => 1 := (D.initial_affine hz).g
      rw [field,h1,Parabolic.Graph.form_one,inner_neg_neg,
        real_inner_self_eq_norm_sq]
      have hn : ‖(e.val : Space)‖ = 1 := he
      rw [hn]
      ring
    change √(I.slab.product.metric (0,x) (I.W (0,x)) (I.W (0,x))) = 1
    rw [hW,hg,hm,Real.sqrt_one]
  · change |I.p (0,x)| = 0
    rw [hp,abs_zero]
  · change I.wave.size (0,x) I.θ (AngularGeometry.two (I.C (0,x))) = 0
    rw [hC,map_zero,hs]
  · change I.wave.size (0,x) I.θ (AngularGeometry.one (I.Z (0,x))) = 0
    rw [hZ,map_zero,hs]

end Direction

/-- For a cap of size zero the angular cap bounds hold on every section and in every direction. The
left sides are at most one and zero. -/
theorem angularCaps_zero (hz : D.capSizeValue = 0) : D.AngularCaps := by
  intro θ z a e he
  have H := D.zero_lengths θ z a e he hz
  have hn {m : FixedFace.TurnLength} (r : ℝ≥0∞)
      (hm : ∀ y, (D.direction θ z a e he).length m ((D.direction θ z a e he).point (0,y)) = 0) :
      (D.direction θ z a e he).capNorm r m = 0 := by
    rw [FaceDirection.capNorm,funext hm]
    exact eLpNorm_zero'
  constructor
  · rw [FaceDirection.capNorm,funext fun y => (H y).1]
    refine (eLpNorm_exponent_top (f := fun _ : X => (1:ℝ))).trans_le ?_
    exact eLpNormEssSup_le_of_ae_bound (.of_forall fun _ => norm_one.trans_le P.one_le_Ko)
  · rw [hn ⊤ fun y => (H y).2.1,hn 2 fun y => (H y).2.2.1,hn 2 fun y => (H y).2.2.2]
    simp

/-- A record whose cap has size zero is an input of `st:a19-angular-heat:setting`. -/
def zeroInput (hz : D.capSizeValue = 0) : FaceInput P S h η where
  toFaceRecord := D
  angularCaps := D.angularCaps_zero hz

end Curvature.Optical.Buffer.FaceRecord
