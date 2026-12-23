import Curvature.Dispersive.Rays.Regularity
import Curvature.Optical.FixedFace.Broad.FaceSizes
import Curvature.Optical.FixedFace.Ordinary.Data
import Curvature.Optical.FixedFace.Ordinary.Quotient
import Curvature.Optical.FixedFace.ProjectedPointwise
import Curvature.Optical.PhaseSlab.Screen

/-!
# The scalar fields of a fixed face in terms of the phase

For `st:fd152-2:ordinary`. The trace `τ`, its section gradient, `μ` and `Bb` of the increasing phase
are the fields of the fixed-face charts. The fields `κ, κ̄, k_P, d, ν` are smooth screen tensors.
The fifth curvature size is the size of `β̲`.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere ChartPlane)
open Bel (ChartPoint ChartSpace)
open Bel.Null (Index axis)
open Cylinder (Base domain)
open Dispersive.Rays (Bb betaBar dTau joint_d joint_kappaBar joint_nu joint_scalar mu)
open NormalizedPhase.Interval (dι)
open Projection

section Screen

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

/-- The covector κ is a screen field at all angles. -/
theorem kappa_field : P.ScreenField (fun p θ => one (P.jet p θ).kappa) where
  smooth := JointTensor.of fun _ hψ => ⟨_,fun _ hθ => comp_kappa hψ hθ⟩
  screen _ hp _ hθ := ContinuousMultilinearMap.ext fun m => (P.laws hp hθ).kappa_proj (m 0)

/-- The covector `κ̄` is a screen field at all angles. -/
theorem kappaBar_field : P.ScreenField (fun p θ => one (P.jet p θ).U) where
  smooth := joint_kappaBar
  screen _ hp _ hθ := ContinuousMultilinearMap.ext fun m => (P.laws hp hθ).U_proj (m 0)

/-- The form `k_P` is a screen field at all angles. -/
theorem second_field : P.ScreenField (fun p θ => two (P.jet p θ).eta) where
  smooth := JointTensor.of fun _ hψ => ⟨_,fun _ hθ => comp_eta hψ hθ⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m => by
    change (P.jet p θ).eta ((P.jet p θ).proj (m 0)) ((P.jet p θ).proj (m 1)) = _
    rw [(P.laws hp hθ).eta_proj_left,(P.laws hp hθ).eta_proj_right]
    rfl

/-- The defects d and ν are screen fields of rank zero at all angles. -/
theorem defect_fields :
    P.ScreenField (fun p θ => Dispersive.Rays.scalar (ℝ × E) (P.jet p θ).d) ∧
      P.ScreenField (fun p θ => Dispersive.Rays.scalar (ℝ × E) (P.jet p θ).nu) :=
  ⟨⟨joint_scalar joint_d,fun _ _ _ _ => ContinuousMultilinearMap.ext fun _ => rfl⟩,
    ⟨joint_scalar joint_nu,fun _ _ _ _ => ContinuousMultilinearMap.ext fun _ => rfl⟩⟩

end Screen

namespace Charts.Opposite

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} {C : Charts B K} {P : SpherePhase B.product}
    {θ : Sphere} (hC : C.Opposite P θ) {p : ChartPoint}
include hC

theorem slices_defect : C.Slices (fun q => Dispersive.Rays.scalar _ (P.jet q θ).d)
    (C.slabField 2) := fun _ hq _ => hC.d hq

theorem slices_nu : C.Slices (fun q => Dispersive.Rays.scalar _ (P.jet q θ).nu)
    (C.slabField 3) := fun _ hq _ => hC.nu hq

/-- The trace of the null form of the phase is the trace `τ` of the charts. -/
theorem trace (hp : p ∈ Lapse.slab S) : PhaseSlab.tau P p θ = C.tau p := by
  obtain ⟨e,he⟩ := PhaseSlab.exists_frame P hp.1 (mem_univ θ)
  have h₀ (i : Fin 2) : e i = (0,orth (B.g p) (V B C.U p) (e i).2) :=
    (PhaseSlab.proj_of_mem P (he.mem i)).symm.trans (hC.proj hp (e i))
  have h₁ (i : Fin 2) : (e i).1 = 0 := congrArg Prod.fst (h₀ i)
  have h₂ (i : Fin 2) : orth (B.g p) (V B C.U p) (e i).2 = (e i).2 :=
    (congrArg Prod.snd (h₀ i)).symm
  have hf : Projection.ScreenPair (B.g p) (V B C.U p) fun i => (e i).2 := by
    refine ⟨fun i => ?_,fun i j => ?_⟩
    · rw [← h₂ i]
      exact C.orth_screen hp _
    · refine Eq.trans ?_ (he.ortho i j)
      change _ = B.metric p (e i) (e j)
      rw [Lapse.Fields.metric_apply,h₁,mul_zero,zero_mul,zero_add]
  rw [he.tau hp.1 (mem_univ θ),Charts.tau,C.screenTrace_pair hp hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hC.chi hp]
  exact congrArg₂ (fun X Y => C.nullForm p X Y) (h₂ i) (h₂ i)

theorem trace_deriv (hp : p ∈ Lapse.slab S) :
    diff B.times (fun q => PhaseSlab.tau P q θ) p = fderivWithin ℝ C.tau (Lapse.slab S) p :=
  (diff_self B _ p).trans (fderivWithin_congr (fun _ hq => hC.trace hq) (hC.trace hp))

theorem slices_dTau : C.Slices (fun q => one (dTau P q θ)) fun q => one (B.dx C.tau q) :=
  fun q hq w => by
    change diff B.times (fun q => PhaseSlab.tau P q θ) q (P.proj q θ (0,w 0)) = _
    rw [hC.trace_deriv hq,hC.proj hq]
    rfl

theorem mass (hp : p ∈ Lapse.slab S) : mu P p θ = C.mass p := by
  rw [mu,hC.trace_deriv hp,hC.trace hp,hC.nu hp,hC.Lbar hp]
  rfl

theorem incoming (hp : p ∈ Lapse.slab S) : Bb P p θ = C.incomingLapse p := by
  rw [Bb,hC.Lbar hp,diff_self]
  exact congrArg (fun L : ChartPoint →L[ℝ] ℝ => L _)
    (fderivWithin_congr (fun q hq => hC.b hq) (hC.b hp))

variable (v : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 S) {z : Base} (hz : z ∈ domain s)
include hs hz

omit hC in
/-- The value of a restricted screen tensor on section vectors. -/
theorem _root_.Curvature.Optical.FixedFace.Charts.form_slices {r : ℕ}
    {F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ}
    {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ} (h : C.Slices F R) (w : Fin r → Heat.Plane.X) :
    PlaneEnergy.form (C.faceField v R z) w =
      F (C.faceIn v z) fun i => (0,fderiv ℝ (C.Φ z.1) (v,z.2) (0,w i)) := by
  rw [C.form_faceField]
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (h _ (C.faceIn_maps v hs hz) _).symm
  exact (C.slope_orth v hs hz (w i)).symm

/-- The size of `β̲` is the last curvature size of the face. -/
theorem size_betaBar : P.size (C.faceIn v z) θ (one (betaBar P (C.faceIn v z) θ)) =
    C.curvatureSizes v hs z 4 := by
  obtain ⟨b,hb,h₀,h₃,-⟩ := C.exists_frame v hs hz
  have hp := C.faceIn_maps v hs hz
  have hN : P.N (C.faceIn v z) θ = (0,V B C.U (C.faceIn v z)) := hC.N hp
  have hm (i j : Slot) : B.metric (C.faceIn v z) (dι (C.face v z) (b i)) (dι (C.face v z) (b j)) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
    have h := metric_apply (B := B) (C.face v z) (b i) (b j)
    rw [C.incl_face v hp.1] at h
    exact h.symm.trans (hb i j)
  have hf : P.ScreenPair (C.faceIn v z) θ fun i => dι (C.face v z) (axis b i) := by
    refine ⟨fun a => ?_,fun a c => ?_⟩
    · rw [P.plane_proj hp.1 (mem_univ θ)]
      refine Jet.Laws.proj_eq (j := P.jet (C.faceIn v z) θ) ?_ ?_
      · refine Eq.trans (congrArg (B.metric (C.faceIn v z) _) h₀.symm)
          ((hm _ _).trans (if_neg ?_))
        fin_cases a <;> decide
      · refine Eq.trans (congrArg (B.metric (C.faceIn v z) _) (hN.trans h₃.symm))
          ((hm _ _).trans (if_neg ?_))
        fin_cases a <;> decide
    · refine (hm _ _).trans ?_
      fin_cases a <;> fin_cases c <;> simp
  have hl : P.L (C.faceIn v z) θ = B.T (C.faceIn v z) + (0,V B C.U (C.faceIn v z)) := hC.L hp
  have hb' : P.B (C.faceIn v z) θ = B.T (C.faceIn v z) - (0,V B C.U (C.faceIn v z)) := hC.Lbar hp
  rw [C.curvatureSizes_slab v hs hz hb h₀ h₃,hf.size_one hp.1 (mem_univ θ)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Dispersive.Rays.betaBar_apply,hf.fix hp.1 (mem_univ θ) i,B.product_four,hl,hb']

end Charts.Opposite

end Curvature.Optical.FixedFace
