import Curvature.Optical.FixedFace.Fields

/-!
# The expansion, the mass scalar and the incoming derivatives over the slab

Definition `st:fd109-2:ordinary-data`, the fields. Over the closed slab the expansion `τ` is the
trace of `χ` over the screen, the shear is `χ̂ = χ - τγ/2` and `μ = Bτ - ντ`. The derivatives `Bb`
and `∇_B^P χ̂` along the incoming vector `B = T - V` use the one sided derivatives of the slab.
All these fields are smooth up to the time faces.
-/

open Filter Function Module Set
open scoped ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply trace trace_eq two two_apply)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open Heat.Plane (X)
open PlaneEnergy (form)
open Projection
open Sharp.Frame (SlabField Smooth)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} {r : ℕ} {p : ChartPoint}

theorem slice_symm (hp : p ∈ Lapse.slab S) (v w : ChartSpace) : B.g p v w = B.g p w v :=
  B.symmetric p hp v w

theorem metric_invertible (hp : p ∈ Lapse.slab S) : (B.g p).IsInvertible := by
  refine Form.invertible_of_injective ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
  by_contra h
  exact (B.positive hp v h).ne' (by rw [hv]; rfl)

/-- The derivative of a smooth function along a smooth field. -/
theorem along_smooth (B : Lapse.Framed S) {f : ChartPoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) {Y : ChartPoint → ChartPoint}
    (hY : ContDiffOn ℝ ∞ Y (Lapse.slab S)) :
    ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ f (Lapse.slab S) p (Y p)) (Lapse.slab S) :=
  (hf.fderivWithin B.unique (by simp)).clm_apply hY

namespace Charts

variable (C : Charts B K)

/-! ## The trace over the screen -/

/-- The trace of a slice form over the screen, by the inverse of the slice metric. -/
def screenTrace (Q : Form ChartSpace) (p : ChartPoint) : ℝ :=
  trace (B.g p) (pullForm (orth (B.g p) (V B C.U p)) Q)

/-- An orthonormal screen pair reproduces the projection onto the screen. -/
theorem orth_expand (hp : p ∈ Lapse.slab S) {f : Fin 2 → ChartSpace}
    (hf : ScreenPair (B.g p) (V B C.U p) f) (v : ChartSpace) :
    orth (B.g p) (V B C.U p) v = ∑ i, B.g p v (f i) • f i := by
  have h := (hf.triple (C.V_unit hp) (slice_symm hp)).expand (by simp) v
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero,Fin.cons_succ] at h
  rw [orth_apply]
  refine (sub_eq_iff_eq_add'.mpr h).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [slice_symm hp]

theorem screenTrace_pair (hp : p ∈ Lapse.slab S) {f : Fin 2 → ChartSpace}
    (hf : ScreenPair (B.g p) (V B C.U p) f) (Q : Form ChartSpace) :
    C.screenTrace Q p = ∑ i, Q (f i) (f i) := by
  have ho (i : Fin 2) : orth (B.g p) (V B C.U p) (f i) = f i := by
    rw [orth_apply,hf.normal,zero_smul,sub_zero]
  have hi (v : ChartSpace) : orth (B.g p) (V B C.U p) (orth (B.g p) (V B C.U p) v) =
      orth (B.g p) (V B C.U p) v := by
    rw [C.orth_expand hp hf v,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,ho]
  refine (trace_eq (metric_invertible hp) (slice_symm hp) (C.orth_expand hp hf)
    fun v w => ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
  · exact congrArg (fun x => Q x _) (hi v)
  · exact congrArg₂ (fun x y => Q x y) (ho i) (ho i)

/-- The trace of a smooth slice form is smooth up to the time faces. -/
theorem screenTrace_smooth {Q : ChartPoint → Form ChartSpace}
    (hQ : ContDiffOn ℝ ∞ Q (Lapse.slab S)) :
    ContDiffOn ℝ ∞ (fun p => C.screenTrace (Q p) p) (Lapse.slab S) := by
  have hg := Lapse.Framed.regular B.smooth_g
  have hi : ContDiffOn ℝ ∞ (fun p => (B.g p).inverse) (Lapse.slab S) := fun p hp =>
    (metric_invertible hp).contDiffAt_map_inverse.comp_contDiffWithinAt p (hg p hp)
  have ho := C.orth_smooth
  have h : ContDiffOn ℝ ∞ (fun p => ∑ a, Q p (orth (B.g p) (V B C.U p) (finBasis ℝ ChartSpace a))
      (orth (B.g p) (V B C.U p) ((B.g p).inverse
        ((finBasis ℝ ChartSpace).coord a).toContinuousLinearMap))) (Lapse.slab S) :=
    ContDiffOn.sum fun a _ => (hQ.clm_apply (ho.clm_apply contDiffOn_const)).clm_apply
      (ho.clm_apply (hi.clm_apply contDiffOn_const))
  exact h

/-! ## The fields -/

/-- The expansion `τ = tr_γ χ`. -/
def tau (p : ChartPoint) : ℝ := C.screenTrace (C.nullForm p) p

/-- The shear `χ̂ = χ - τγ/2`, used on the screens. -/
def shearHat (p : ChartPoint) : Form ChartSpace := C.nullForm p - (C.tau p / 2) • B.g p

/-- The mass scalar `μ = Bτ - ντ`. -/
def mass (p : ChartPoint) : ℝ :=
  fderivWithin ℝ C.tau (Lapse.slab S) p (Lbar B C.U p) - C.deltaPlus p * C.tau p

/-- The derivative `Bb` of the null lapse. -/
def incomingLapse (p : ChartPoint) : ℝ :=
  fderivWithin ℝ (b B C.U) (Lapse.slab S) p (Lbar B C.U p)

/-- The incoming derivative `∇_B^P χ̂` of the shear. -/
def incomingShear (p : ChartPoint) : ChartSpace [×2]→L[ℝ] ℝ :=
  C.nablaP (fun y => two (C.shearHat y)) p (Lbar B C.U p)

/-! ## Smoothness up to the time faces -/

theorem V_contDiff : ContDiffOn ℝ ∞ (V B C.U) (Lapse.slab S) := C.V_smooth.smooth

theorem L_contDiff : ContDiffOn ℝ ∞ (L B C.U) (Lapse.slab S) := C.L_smooth.smooth

theorem Lbar_contDiff : ContDiffOn ℝ ∞ (Lbar B C.U) (Lapse.slab S) :=
  (smooth_T B).smooth.sub (contDiffOn_const.prodMk C.V_contDiff)

theorem b_contDiff : ContDiffOn ℝ ∞ (b B C.U) (Lapse.slab S) := by
  have h : ContDiffOn ℝ ∞ (fun p => (-B.dT C.U p)⁻¹) (Lapse.slab S) :=
    ((along_smooth B.toFramed C.smooth_U.smooth (smooth_T B).smooth).neg).inv fun p hp => by
      exact (neg_pos.mpr (C.negative p hp)).ne'
  refine h.congr fun p hp => ?_
  rw [C.optical p hp,neg_neg]
  rfl

theorem log_b_smooth : ContDiffOn ℝ ∞ (fun y => Real.log (b B C.U y)) (Lapse.slab S) :=
  C.b_contDiff.log fun _ hp => (C.b_pos hp).ne'

theorem kappa_smooth : ContDiffOn ℝ ∞ C.kappa (Lapse.slab S) :=
  B.second_smooth.clm_apply C.V_contDiff

theorem kappaBar_smooth : ContDiffOn ℝ ∞ C.kappaBar (Lapse.slab S) :=
  C.kappa_smooth.sub (acceleration_smooth B)

theorem zeta_smooth : ContDiffOn ℝ ∞ C.zeta (Lapse.slab S) :=
  C.kappa_smooth.add (B.dx_smooth C.log_b_smooth)

theorem delta_smooth : ContDiffOn ℝ ∞ C.delta (Lapse.slab S) :=
  C.kappa_smooth.clm_apply C.V_contDiff

theorem accNormal_smooth : ContDiffOn ℝ ∞ C.accNormal (Lapse.slab S) :=
  (acceleration_smooth B).clm_apply C.V_contDiff

theorem deltaMinus_smooth : ContDiffOn ℝ ∞ C.deltaMinus (Lapse.slab S) :=
  C.delta_smooth.sub C.accNormal_smooth

theorem deltaPlus_smooth : ContDiffOn ℝ ∞ C.deltaPlus (Lapse.slab S) :=
  C.delta_smooth.add C.accNormal_smooth

theorem nullForm_smooth : ContDiffOn ℝ ∞ C.nullForm (Lapse.slab S) := by
  have h := B.metric_smooth.clm_comp (B.derivative_smooth C.L_contDiff)
  exact contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w =>
    (h.clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem tau_smooth : ContDiffOn ℝ ∞ C.tau (Lapse.slab S) :=
  C.screenTrace_smooth C.nullForm_smooth

theorem shearHat_smooth : ContDiffOn ℝ ∞ C.shearHat (Lapse.slab S) :=
  C.nullForm_smooth.sub ((C.tau_smooth.div_const 2).smul (Lapse.Framed.regular B.smooth_g))

theorem mass_smooth : ContDiffOn ℝ ∞ C.mass (Lapse.slab S) :=
  (along_smooth B.toFramed C.tau_smooth C.Lbar_contDiff).sub (C.deltaPlus_smooth.mul C.tau_smooth)

theorem incomingLapse_smooth : ContDiffOn ℝ ∞ C.incomingLapse (Lapse.slab S) :=
  along_smooth B.toFramed C.b_contDiff C.Lbar_contDiff

/-- The projected derivative of a smooth tensor along a smooth field is smooth. -/
theorem nablaP_smooth {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ}
    (hR : ContDiffOn ℝ ∞ R (Lapse.slab S)) {Y : ChartPoint → ChartPoint}
    (hY : ContDiffOn ℝ ∞ Y (Lapse.slab S)) :
    ContDiffOn ℝ ∞ (fun p => C.nablaP R p (Y p)) (Lapse.slab S) := by
  let R' := Projection.pull (fun y => orth (B.g y) (V B C.U y)) R
  have hR' : ContDiffOn ℝ ∞ R' (Lapse.slab S) := pull_smooth hR C.orth_smooth
  have hγ : ContDiffOn ℝ ∞ (fun p => slice B.toFramed id (Lapse.slab S) p (Y p))
      (Lapse.slab S) := by
    refine contDiffOn_clm_apply.mpr fun v => ContDiffOn.congr (f := fun p =>
      (B.Γ p (Y p) (0,v)).2) ((B.Γ_smooth.clm_apply hY).clm_apply contDiffOn_const).snd
        fun p hp => ?_
    rw [slice_apply,slab_deriv B.length hp]
    rfl
  have hc : ContDiff ℝ ∞ fun A => Chart.slotAction (E := ChartSpace) r A := by fun_prop
  have ha : ContDiffOn ℝ ∞ (fun p => Chart.slotAction (E := ChartSpace) r
      (slice B.toFramed id (Lapse.slab S) p (Y p))) (Lapse.slab S) := hc.comp_contDiffOn hγ
  exact pull_smooth (((hR'.fderivWithin B.unique (by simp)).clm_apply hY).sub
    (ha.clm_apply hR')) C.orth_smooth

theorem incomingShear_smooth : ContDiffOn ℝ ∞ C.incomingShear (Lapse.slab S) :=
  C.nablaP_smooth (two_smooth C.shearHat_smooth) C.Lbar_contDiff

end Charts
end Curvature.Optical.FixedFace
