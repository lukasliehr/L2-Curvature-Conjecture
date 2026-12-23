import Curvature.Strategy.Provisional.ScreenJets.State

/-!
# The first order fields of a transported datum

For Lemma `st:fd152-3:screen-jets`. At every point of the closed slab, the caps included, the fields
`χ`, `ζ`, `κ̄`, `d`, `ν` and `τ` of a signed phase are the values of the model functions at
`(g,n,p)`, `D_x(g,n,p)` and `k`:
`χ = (b(D_xp - pΓ) - k)(Π·,Π·)`, `ζ = (k(V,·) + b⁻¹D_xb)∘Π`, `κ̄ = (k(V,·) - n⁻¹D_xn)∘Π`,
`d = k(V,V) - n⁻¹D_xn[V]`, `ν = k(V,V) + n⁻¹D_xn[V]` and `τ = g^{il}χ_{il}`.
-/

open Filter Set
open scoped ContDiff Topology
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3
noncomputable section

namespace Curvature.Strategy.Provisional.ScreenJets

open Angular (Space Sphere)
open Chart (Form christoffel)
open Dispersive.Rays (TransportedDatum)
open NormalFoliation (sliceHessian_apply)
open Optical.BoundaryOptics (Input JetInput slab spatial)
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (tau)

variable {S : ℝ} (T : TransportedDatum S) (σ : Sign) (θ : Sphere) {t : ℝ}

/-- The boundary input with the values of the signed phase at one angle. -/
def input : Input S := (seedVacuum T σ).input (seedArgument σ θ)

theorem input_jet : JetInput (T.phase σ) θ (input T σ θ) := seedVacuum_jet T σ θ

variable (ht : t ∈ Icc 0 S) (x : Space)
include ht

theorem mem_slab : ((t,x) : Event) ∈ slab S := Optical.ClosedData.mem (p := (t,x)) ht

theorem input_regular : (input T σ θ).regular (t,x) :=
  jet_regular (input_jet T σ θ) (mem_slab ht x) (mem_univ θ)

theorem input_b : (input T σ θ).b (t,x) = nullLapse (coefficients T σ θ t x) :=
  ((input_jet T σ θ).b (mem_slab ht x)).symm.trans (T.phase_b (p := (t,x)) ht)

theorem input_N : (input T σ θ).N (t,x) = unit (coefficients T σ θ t x) :=
  congrArg Prod.snd (((input_jet T σ θ).N (mem_slab ht x)).symm.trans
    (T.phase_N (p := (t,x)) ht))

theorem input_proj : (input T σ θ).proj (t,x) = screen (coefficients T σ θ t x) :=
  ContinuousLinearMap.ext fun v => congrArg Prod.snd
    (((input_jet T σ θ).proj (mem_slab ht x) ((0:ℝ),v)).symm.trans
      (T.phase_proj (p := (t,x)) ht ((0:ℝ),v)))

theorem input_k : (input T σ θ).k (t,x) = T.slab.k (t,x) :=
  have H := input_jet T σ θ
  (input T σ θ).k_slab T.slab H.times H.lapse H.metric (mem_slab ht x)

/-! ### The differentials of the coefficients -/

theorem fderiv_metric : fderiv ℝ (fun y : Space => T.slab.slice (t,y)) x =
    (ContinuousLinearMap.fst ℝ (Form Space) (ℝ × (Space →L[ℝ] ℝ))).comp
      (fderiv ℝ (coefficients T σ θ t) x) :=
  ((coefficients_smooth (T := T) (σ := σ) (θ := θ) ht).differentiable (by simp)
    x).hasFDerivAt.fst.fderiv

theorem fderiv_lapse : fderiv ℝ (fun y : Space => T.slab.n (t,y)) x =
    ((ContinuousLinearMap.fst ℝ ℝ (Space →L[ℝ] ℝ)).comp
      (.snd ℝ (Form Space) (ℝ × (Space →L[ℝ] ℝ)))).comp (fderiv ℝ (coefficients T σ θ t) x) :=
  ((coefficients_smooth (T := T) (σ := σ) (θ := θ) ht).differentiable (by simp)
    x).hasFDerivAt.snd.fst.fderiv

theorem fderiv_momentum : fderiv ℝ (fun y : Space => T.momentum σ (t,y) θ) x =
    ((ContinuousLinearMap.snd ℝ ℝ (Space →L[ℝ] ℝ)).comp
      (.snd ℝ (Form Space) (ℝ × (Space →L[ℝ] ℝ)))).comp (fderiv ℝ (coefficients T σ θ t) x) :=
  ((coefficients_smooth (T := T) (σ := σ) (θ := θ) ht).differentiable (by simp)
    x).hasFDerivAt.snd.snd.fderiv

/-- The Christoffel coefficients of the slice. -/
theorem connection_eq : connection (state T σ θ t x) =
    christoffel (fun y : Space => T.slab.slice (t,y)) x := by
  rw [christoffel,fderiv_metric T σ θ ht]
  rfl

theorem fderiv_logLapse : fderiv ℝ (fun y : Space => Real.log (T.slab.n (t,y))) x =
    logLapse (state T σ θ t x) := by
  have hn : DifferentiableAt ℝ (fun y : Space => T.slab.n (t,y)) x :=
    ((slab_lapse_smooth T).spatial ht).differentiable (by simp) x
  rw [(hn.hasFDerivAt.log (T.slab.positive t ht x).ne').fderiv,fderiv_lapse T σ θ ht]
  rfl

theorem fderiv_logb : fderiv ℝ (fun y : Space => Real.log (nullLapse (coefficients T σ θ t y))) x =
    (nullLapse (coefficients T σ θ t x))⁻¹ • (fderiv ℝ nullLapse (coefficients T σ θ t x)).comp
      (fderiv ℝ (coefficients T σ θ t) x) := by
  have hq := coefficients_regular (T := T) (σ := σ) (θ := θ) ht x
  have h₁ := ((smooth_nullLapse.contDiffAt (isOpen_regular.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt
  have h₂ := ((coefficients_smooth (T := T) (σ := σ) (θ := θ) ht).differentiable (by simp)
    x).hasFDerivAt
  exact ((h₁.comp x h₂).log (nullLapse_pos hq).ne').fderiv

/-- A spatial derivative of a field of the input is the derivative of its slice. -/
theorem input_dx {f : Event → ℝ} {g : Space → ℝ} (hf : Coarea.ExtendsAt ∞ (slab S) (t,x) f)
    (hg : ∀ y, f (t,y) = g y) : Optical.BoundaryOptics.dx S f (t,x) = fderiv ℝ g x := by
  have h := (Optical.ClosedData.slice_fderiv (z := ((t,x) : Event)) ht
    ((hf.regular (mem_slab ht x)).differentiableWithinAt (by simp))).fderiv
  rw [show (fun y : Space => f (t,y)) = g from funext hg] at h
  exact h.symm

/-! ### The first order fields -/

/-- `χ = (b(D_xp - pΓ) - k)(Π·,Π·)`. -/
theorem input_chi : (input T σ θ).chi (t,x) = chi (state T σ θ t x) := by
  have H := input_jet T σ θ
  have hz := mem_slab ht x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have hu : (NormalFoliation.slice (input T σ θ).u t : Space → ℝ) = fun y => -T.v σ (t,y) θ :=
    funext fun y => H.phase (mem_slab ht y)
  have hd : fderiv ℝ (fun y : Space => -T.v σ (t,y) θ) = fun y => -T.momentum σ (t,y) θ :=
    funext fun y => fderiv_fun_neg
  have hh : (NormalFoliation.slice (spatial (input T σ θ).a) t : Space → Form Space) =
      fun y => T.slab.slice (t,y) := funext fun y => H.metric (mem_slab ht y)
  rw [(input T σ θ).chi_eq hz (input_regular T σ θ ht x) u v,input_b T σ θ ht x,
    input_k T σ θ ht x,input_proj T σ θ ht x]
  change -_ * NormalFoliation.sliceHessian (NormalFoliation.slice (spatial (input T σ θ).a) t)
    (NormalFoliation.slice (input T σ θ).u t) x _ _ - _ = _
  rw [hu,hh,sliceHessian_apply,hd,fderiv_fun_neg,fderiv_momentum T σ θ ht x,
    ← connection_eq T σ θ ht x]
  have e (b a c d : ℝ) : -b * (-a - -c) - d = b * (a - c) - d := by ring
  exact e _ _ _ _

theorem jet_chi (X Y : Event) : ((T.phase σ).jet (t,x) θ).chi X Y =
    chi (state T σ θ t x) X.2 Y.2 := by
  rw [(input_jet T σ θ).chi (mem_slab ht x),input_chi T σ θ ht x]

/-- `ζ = (k(V,·) + b⁻¹D_xb)∘Π`. -/
theorem jet_zeta (X : Event) : ((T.phase σ).jet (t,x) θ).zeta X =
    zeta (state T σ θ t x) X.2 := by
  have hz := mem_slab ht x
  have hr := input_regular T σ θ ht x
  have hb := (input T σ θ).b_ext hz hr
  have hp : 0 < (input T σ θ).b (t,x) := by
    rw [input_b T σ θ ht x]
    exact nullLapse_pos (coefficients_regular ht x)
  have hl : Coarea.ExtendsAt ∞ (slab S) (t,x) (Real.log ∘ (input T σ θ).b) := hb.log hz hp
  rw [(input_jet T σ θ).zeta hz,input_N T σ θ ht x,input_k T σ θ ht x,input_proj T σ θ ht x,
    input_dx ht x hl fun y => congrArg Real.log (input_b T σ θ ht y),fderiv_logb T σ θ ht x]
  rfl

private theorem lapse_dx : Optical.BoundaryOptics.dx S (Real.log ∘ (input T σ θ).a.n) (t,x) =
    logLapse (state T σ θ t x) := by
  have hz := mem_slab ht x
  have hl : Coarea.ExtendsAt ∞ (slab S) (t,x) (Real.log ∘ (input T σ θ).a.n) :=
    ((input T σ θ).n_ext _ hz).log hz ((input T σ θ).positive _ hz)
  rw [input_dx ht x hl fun y => congrArg Real.log ((input_jet T σ θ).lapse (mem_slab ht y)),
    fderiv_logLapse T σ θ ht x]

/-- `κ̄ = (k(V,·) - n⁻¹D_xn)∘Π`. -/
theorem jet_U (X : Event) : ((T.phase σ).jet (t,x) θ).U X =
    kappaBar (state T σ θ t x) X.2 := by
  rw [jet_kappaBar (input_jet T σ θ) (mem_slab ht x),input_N T σ θ ht x,input_k T σ θ ht x,
    input_proj T σ θ ht x,lapse_dx T σ θ ht x]
  rfl

/-- `d = k(V,V) - n⁻¹D_xn[V]` and `ν = k(V,V) + n⁻¹D_xn[V]`. -/
theorem jet_defect : ((T.phase σ).jet (t,x) θ).d = defect (state T σ θ t x) ∧
    ((T.phase σ).jet (t,x) θ).nu = nu (state T σ θ t x) := by
  have h₁ : (input T σ θ).delta (t,x) = T.slab.k (t,x) (unit (coefficients T σ θ t x))
      (unit (coefficients T σ θ t x)) := by
    rw [Input.delta,input_N T σ θ ht x,input_k T σ θ ht x]
  have h₂ : (input T σ θ).q (t,x) = logLapse (state T σ θ t x)
      (unit (coefficients T σ θ t x)) := by
    rw [← input_N T σ θ ht x,← lapse_dx T σ θ ht x]
    rfl
  obtain ⟨h₃,h₄⟩ := jet_defects (input_jet T σ θ) (mem_slab ht x)
  exact ⟨h₃.trans (congrArg₂ (· - ·) h₁ h₂),h₄.trans (congrArg₂ (· + ·) h₁ h₂)⟩

theorem input_tau : (input T σ θ).tau (t,x) = trace (state T σ θ t x) := by
  rw [Input.tau,Input.raised,input_chi T σ θ ht x,(input_jet T σ θ).metric (mem_slab ht x)]
  rfl

/-- `τ = g^{il}χ_{il}`. -/
theorem jet_tau : tau (T.phase σ) (t,x) θ = trace (state T σ θ t x) :=
  (jet_trace (input_jet T σ θ) (mem_slab ht x) (mem_univ θ)).trans (input_tau T σ θ ht x)

end Curvature.Strategy.Provisional.ScreenJets
