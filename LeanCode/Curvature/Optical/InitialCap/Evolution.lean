import Curvature.Optical.BoundaryOptics.Mass
import Curvature.Optical.InitialCap.Expansion
import Curvature.Optical.NormalRays.Momentum.Regular

/-!
# Uniform physical cap traces

Theorem `st:a16-optical-cap:traces`. A vacuum normal product starts from the physical pair of a cap
input, and an increasing optical function starts from its prepared seed. At time zero the null
lapse, the normal and the projected forms are the spatial fields of the slice in every direction,
by the vacuum identities at the initial boundary. Hence their derivatives at a fixed Cartesian
point agree as well, and the bounds of Lemma `st:fd096-3:expansion` hold for them. The leaves need
not be maximal.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation Curvature.Optical.Slab
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Inversion (Seed)
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Heat (Profiles)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)
open BoundaryOptics (Input slab spatial grad dx diff)
open ClosedData (times)
open Elliptic.ScalarChart (tensorSquare)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The null second form of a slice is symmetric where the phase is regular. -/
theorem Slice.chi_flip (C : Slice) (w : Sphere) (x : Ambient) (hx : Dx C.u w x ≠ 0) :
    (C.chi w x).flip = C.chi w x := by
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun e => ?_
  have hu : ContDiffAt ℝ 2 (C.phase w) x := ((phase_smooth C.seed w).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt
  change -(C.b w x * (C.phys w).hess (C.phase w) x (C.proj w x e) (C.proj w x a)) -
      form (C.k x) (C.proj w x e) (C.proj w x a) =
    -(C.b w x * (C.phys w).hess (C.phase w) x (C.proj w x a) (C.proj w x e)) -
      form (C.k x) (C.proj w x a) (C.proj w x e)
  rw [(C.phys w).hess_symmetric hx hu,RicciCoordinates.form_symm (C.symmetric x)]

/-- A vacuum normal product on `[0,c] × ℝ³` with local smooth extensions at both time boundaries,
and a jointly smooth function on its product with the sphere, extended in the same way, which
solves `Tu = |d_x u|` in every direction. -/
structure VacuumPhase (c : ℝ) where
  pos : 0 < c
  a : NormalFoliation.Data (E := Ambient) (times 0 c) Ambient
  vacuum : a.smooth.Vacuum
  positive : ∀ z ∈ slab c, 0 < a.n z
  metric : ∀ t ∈ Icc 0 c, IsRiemannian 𝓘(ℝ,Ambient) (a.h t)
  smooth_n : Slab.Smooth (Icc 0 c) a.n
  smooth_h : Slab.Smooth (Icc 0 c) (spatial a)
  u : NormalData.Family
  smooth_u : Slab.SmoothParam NormalData.Model (Icc 0 c) u
  eikonal : ∀ z ∈ slab c, ∀ w : Sphere,
    (a.n z)⁻¹ * derivWithin (fun t => u (t,z.2,w)) (Icc 0 c) z.1 =
      √(spatial a z (grad a (fun q => u (q.1,q.2,w)) z) (grad a (fun q => u (q.1,q.2,w)) z))

namespace VacuumPhase
variable {c : ℝ} (Y : VacuumPhase c) (w : Sphere) (x : Ambient)

/-- The optical function in one direction. -/
def input : Input c where
  pos := Y.pos
  a := Y.a
  vacuum := Y.vacuum
  positive := Y.positive
  metric := Y.metric
  n_ext z hz := Coarea.ExtendsAt.germ_iff.mpr (Y.smooth_n z hz)
  h_ext z hz := Coarea.ExtendsAt.germ_iff.mpr (Y.smooth_h z hz)
  u := fun q => Y.u (q.1,q.2,w)
  u_ext z hz := Coarea.ExtendsAt.germ_iff.mpr (NormalData.fixed_angle Y.smooth_u w z hz)
  eikonal z hz := Y.eikonal z hz w

/-- The restriction to the sections at time zero of the spatial differential of a function on the
slab, extended by projection. -/
def sectionD (f : ℝ × Ambient → ℝ) : Ambient →L[ℝ] ℝ :=
  (dx c f (0,x)).comp ((Y.input w).proj (0,x))

/-- The physical fields at time zero, defined from the spacetime connection, for the initial
metric and second form with matrices `g` and `k`. The mass aspect is `Bτ-ντ` and the ingoing
derivative of the null lapse is `Bb`, with time derivatives from the interior. -/
def arrays (g k : Field) : Arrays where
  g := g
  k := k
  n x := Y.a.n (0,x)
  b w x := (Y.input w).b (0,x)
  N w x := (Y.input w).N (0,x)
  proj w x := (Y.input w).proj (0,x)
  chi w x := (Y.input w).chi (0,x)
  kP w x := pull ((Y.input w).k (0,x)) ((Y.input w).proj (0,x))
  tau w x := (Y.input w).tau (0,x)
  kappa w x := ((Y.input w).k (0,x) ((Y.input w).N (0,x))).comp ((Y.input w).proj (0,x))
  kappaBar w x := ((Y.input w).k (0,x) ((Y.input w).N (0,x))).comp ((Y.input w).proj (0,x)) -
    Y.sectionD w x (Real.log ∘ Y.a.n)
  zeta w x := ((Y.input w).k (0,x) ((Y.input w).N (0,x))).comp ((Y.input w).proj (0,x)) +
    Y.sectionD w x (Real.log ∘ (Y.input w).b)
  dlogb w x := Y.sectionD w x (Real.log ∘ (Y.input w).b)
  d w x := (Y.input w).defect (0,x)
  nu w x := (Y.input w).nu (0,x)
  M w x := (Y.input w).mass (0,x)
  H w x := diff c (Y.input w).b (0,x) ((Y.input w).B (0,x))

/-! ## The fields at time zero are the spatial fields -/

include Y in
theorem mem_zero : ((0,x) : ℝ × Ambient) ∈ slab c := ClosedData.mem (left_mem_Icc.mpr Y.pos.le)

include Y in
/-- The spatial differential at time zero is the one of the restriction. -/
theorem dx_zero {f : ℝ × Ambient → ℝ} (hf : Coarea.ExtendsAt ∞ (slab c) (0,x) f) :
    dx c f (0,x) = fderiv ℝ (fun y => f (0,y)) x :=
  (ClosedData.slice_fderiv (z := ((0,x) : ℝ × Ambient)) (Y.mem_zero x).1
    ((hf.regular (Y.mem_zero x)).differentiableWithinAt (by simp))).fderiv.symm

section Identify
variable {Y} {C : Slice} (hg : ∀ x, spatial Y.a (0,x) = field C.g x)
  (hu : ∀ x w, Y.u (0,x,w) = C.u (x,w)) (hr : ∀ w x, Dx C.u w x ≠ 0)

include hu in
theorem differential : dx c (Y.input w).u (0,x) = Dx C.u w x := by
  refine (Y.dx_zero x ((Y.input w).u_ext _ (Y.mem_zero x))).trans ?_
  exact congrArg (fun f : Ambient → ℝ => fderiv ℝ f x) (funext fun y => hu y w)

include hu hr in
theorem regular_zero : (Y.input w).regular (0,x) := by
  rw [Input.regular,differential w x hu]
  exact hr w x

include hg hu in
theorem gradient_zero : grad Y.a (Y.input w).u (0,x) = (C.phys w).grad (C.phase w) x := by
  rw [grad,differential w x hu,hg]
  rfl

include hg hu in
theorem b_zero : (Y.input w).b (0,x) = C.b w x := by
  rw [(Y.input w).b_eq (Y.mem_zero x)]
  change (√(spatial Y.a (0,x) (grad Y.a (Y.input w).u (0,x)) (grad Y.a (Y.input w).u (0,x))))⁻¹ = _
  rw [gradient_zero w x hg hu,hg]
  rfl

include hg hu in
theorem N_zero : (Y.input w).N (0,x) = C.N w x := by
  rw [Input.N,b_zero w x hg hu,neg_smul]
  exact congrArg (fun v => -(C.b w x • v)) (gradient_zero w x hg hu)

include hg hu in
theorem proj_zero : (Y.input w).proj (0,x) = C.proj w x := by
  rw [Input.proj,N_zero w x hg hu]
  change _ - (spatial Y.a (0,x) (C.N w x)).smulRight (C.N w x) = _
  rw [hg]
  rfl

variable (hk : ∀ w x, (Y.input w).k (0,x) = field C.k x) (hn : ∀ x, Y.a.n (0,x) = C.n x)

include hg hu hr hk in
theorem chi_zero : (Y.input w).chi (0,x) = C.chi w x := by
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun e => ?_
  rw [(Y.input w).chi_eq (Y.mem_zero x) (regular_zero w x hu hr),b_zero w x hg hu,
    proj_zero w x hg hu,hk,neg_mul]
  have h₁ : NormalFoliation.slice (spatial (Y.input w).a) 0 = field C.g := funext hg
  have h₂ : NormalFoliation.slice (Y.input w).u 0 = C.phase w := funext fun y => hu y w
  rw [h₁,h₂]
  rfl

include hg hu hr hk in
theorem tau_zero : (Y.input w).tau (0,x) = C.tau w x := by
  rw [Input.tau,Input.raised,chi_zero w x hg hu hr hk]
  change Chart.traceL ((spatial Y.a (0,x)).inverse.comp (C.chi w x)) = _
  rw [hg]
  rfl

include hg hu hr hk in
theorem normSq_zero : (Y.input w).normSq (0,x) = C.chiSq w x := by
  rw [Input.normSq,Input.adjoint,Input.raised,chi_zero w x hg hu hr hk,C.chi_flip w x (hr w x)]
  change Chart.traceL (((spatial Y.a (0,x)).inverse.comp (C.chi w x)).comp
    ((spatial Y.a (0,x)).inverse.comp (C.chi w x))) = _
  rw [hg]
  rfl

include hg hu hk hn in
theorem lapse_zero : (Y.input w).defect (0,x) = C.d w x ∧ (Y.input w).nu (0,x) = C.nu w x := by
  have h₁ : (Y.input w).delta (0,x) = field C.k x (C.N w x) (C.N w x) := by
    rw [Input.delta,N_zero w x hg hu,hk]
  have h₂ : (Y.input w).q (0,x) = C.normal w x fun y => Real.log (C.n y) := by
    rw [(Y.input w).q_spatial (Y.mem_zero x),N_zero w x hg hu]
    refine congrArg (fun f : Ambient → ℝ => fderiv ℝ f x (C.N w x)) (funext fun y => ?_)
    exact congrArg Real.log (hn y)
  constructor
  · change (Y.input w).delta (0,x) - (Y.input w).q (0,x) = _
    rw [h₁,h₂]
    rfl
  · change (Y.input w).delta (0,x) + (Y.input w).q (0,x) = _
    rw [h₁,h₂]
    rfl

include hg hu hr hk hn in
/-- The boundary value of `Bτ-ντ`. -/
theorem mass_zero : (Y.input w).mass (0,x) = C.M w x := by
  rw [(Y.input w).mass_eq (Y.mem_zero x) (regular_zero w x hu hr),N_zero w x hg hu,
    normSq_zero w x hg hu hr hk,(lapse_zero w x hg hu hk hn).1,(lapse_zero w x hg hu hk hn).2,
    tau_zero w x hg hu hr hk]
  have h : NormalFoliation.slice (Y.input w).tau 0 = C.tau w :=
    funext fun y => tau_zero w y hg hu hr hk
  rw [h,neg_mul]
  rfl

include hg hu hr hk hn in
/-- The boundary value of `Bb`. -/
theorem incoming_zero :
    diff c (Y.input w).b (0,x) ((Y.input w).B (0,x)) = C.H w x := by
  rw [(Y.input w).incoming_b (Y.mem_zero x) (regular_zero w x hu hr),N_zero w x hg hu,
    b_zero w x hg hu,(lapse_zero w x hg hu hk hn).1]
  have h : NormalFoliation.slice (Y.input w).b 0 = C.b w := funext fun y => b_zero w y hg hu
  rw [h,neg_mul]
  rfl

include hg hu in
theorem section_zero {f : ℝ × Ambient → ℝ} {f₀ : Ambient → ℝ}
    (hf : Coarea.ExtendsAt ∞ (slab c) (0,x) f) (h : ∀ y, f (0,y) = f₀ y) :
    Y.sectionD w x f = C.dP w x f₀ := by
  rw [sectionD,Y.dx_zero x hf,proj_zero w x hg hu,funext h]
  rfl

include hg hu hr hk hn in
/-- The fields defined from the spacetime connection are the spatial fields of the slice. -/
theorem arrays_eq : Y.arrays C.g C.k = C.arrays := by
  have hb (w : Sphere) (x : Ambient) :
      Y.sectionD w x (Real.log ∘ (Y.input w).b) = C.dlogb w x := by
    refine section_zero w x hg hu (((Y.input w).b_ext (Y.mem_zero x)
      (regular_zero w x hu hr)).log (Y.mem_zero x) ?_) fun y => congrArg Real.log
        (b_zero w y hg hu)
    rw [b_zero w x hg hu]
    exact b_pos C (C.regular fun x w => hr w x) w x
  have hl (w : Sphere) (x : Ambient) :
      Y.sectionD w x (Real.log ∘ Y.a.n) = C.dP w x fun y => Real.log (C.n y) :=
    section_zero w x hg hu (((Y.input w).n_ext _ (Y.mem_zero x)).log (Y.mem_zero x)
      (Y.positive _ (Y.mem_zero x))) fun y => congrArg Real.log (hn y)
  have hκ (w : Sphere) (x : Ambient) : ((Y.input w).k (0,x) ((Y.input w).N (0,x))).comp
      ((Y.input w).proj (0,x)) = C.kappa w x := by
    rw [N_zero w x hg hu,proj_zero w x hg hu,hk]
    rfl
  refine Arrays.ext rfl rfl (funext hn) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine funext fun w => funext fun x => ?_
  · exact b_zero w x hg hu
  · exact N_zero w x hg hu
  · exact proj_zero w x hg hu
  · exact chi_zero w x hg hu hr hk
  · change pull ((Y.input w).k (0,x)) ((Y.input w).proj (0,x)) = _
    rw [hk,proj_zero w x hg hu]
    rfl
  · exact tau_zero w x hg hu hr hk
  · exact hκ w x
  · exact congrArg₂ (· - ·) (hκ w x) (hl w x)
  · exact congrArg₂ (· + ·) (hκ w x) (hb w x)
  · exact hb w x
  · exact (lapse_zero w x hg hu hk hn).1
  · exact (lapse_zero w x hg hu hk hn).2
  · exact mass_zero w x hg hu hr hk hn
  · exact incoming_zero w x hg hu hr hk hn

end Identify
end VacuumPhase

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The product starts from the physical pair of the cap input, its initial lapse solves the maximal
lapse equation with limit one, and the optical function starts from the prepared seed. The second
form at time zero is the one of the leaf, `k(X,Y) = -𝐠(D_X T,Y)`. -/
structure Evolution (D : CutoffInput p) (U : Seed) (s : ℝ) extends VacuumPhase s where
  initial : ∀ x, spatial a (0,x) = field D.h x
  second : ∀ w x, (toVacuumPhase.input w).k (0,x) = field D.l x
  decay : Tendsto (fun x => a.n (0,x)) (cocompact Ambient) (𝓝 1)
  equation : ∀ x, Harmonic.laplacian (chart_metric D).riemannian (fun x => a.n (0,x)) x =
    a.n (0,x) * tensorSquare (chart_metric D) D.l x
  seed : ∀ x w, u (0,x,w) = U (x,w)

namespace Evolution
variable {D : CutoffInput p} {U : Seed} {s : ℝ} (Y : Evolution D U s)

theorem lapse : InitialLapse D fun x => Y.a.n (0,x) where
  smooth := contDiff_iff_contDiffAt.mpr fun x => by
    have h := (Y.smooth_n (0,x) (Y.mem_zero x)).regular (Y.mem_zero x)
    exact contDiffWithinAt_univ.mp (h.comp x (contDiff_const.prodMk contDiff_id).contDiffWithinAt
      fun y _ => Y.mem_zero y)
  positive x := Y.positive _ (Y.mem_zero x)
  decay := Y.decay
  equation := Y.equation

/-- The physical fields of the product at time zero. -/
def fields : Arrays := Y.toVacuumPhase.arrays D.h D.l

end Evolution

/-- Theorem `st:a16-optical-cap:traces`. -/
theorem cap_traces (P : Choices p) (q : Profiles) :
    ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧ ε ≤ P.threshold ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : StripSelection.Frame) {s : ℝ}
        (Y : Evolution D (P.U D hs B) s), D.d.η.toReal ≤ ε →
          (∀ w x, (Y.input w).regular (0,x)) ∧
          Expansion Y.fields (P.U D hs B) q A D.d.η.toReal := by
  obtain ⟨A,ε,hA,hε,hP,h⟩ := expansion P q
  refine ⟨A,ε,hA,hε,hP,fun D hs B s Y he => ?_⟩
  have hx := h D hs B Y.lapse he
  have hf : Y.fields = (slice P D hs B Y.lapse.smooth Y.lapse.positive).arrays :=
    VacuumPhase.arrays_eq (C := slice P D hs B Y.lapse.smooth Y.lapse.positive) Y.initial Y.seed
      hx.regular Y.second fun _ => rfl
  exact ⟨fun w x => VacuumPhase.regular_zero
    (C := slice P D hs B Y.lapse.smooth Y.lapse.positive) w x Y.seed hx.regular,hf ▸ hx⟩
end Curvature.Optical.InitialCap
