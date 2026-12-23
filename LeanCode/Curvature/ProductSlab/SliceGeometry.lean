import Curvature.ProductSlab.Lengths
import Curvature.ProductSlab.Restrict
import Curvature.Restart.Completed.Spaces.Volume

/-!
# The slices of the normal product as Riemannian metrics on ℝ³

For `st:fd156-1:cut`. In the product coordinates a slice carries a smooth field of positive forms
on `ℝ³`. Its volume is the measure `dμ_t`, the spatial frame vectors are an orthonormal basis for
it, and the frame derivatives of a scalar are the values of its differential on this basis. Hence
the square sum of the frame derivatives is the metric length of the differential.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (Form)
open Connection (upperSquares)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.ReferenceCut
open Restart.Completed (Positive leafVolume length pair_frame)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

variable {J : Time.Domain}

/-- Functions of position alone are smooth on the product. -/
theorem slice_constant {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    SmoothScalar A fun q : J × Space => f q.2 := by
  intro p a hp
  refine ⟨fun y => f (bwd a y).2,univ,isOpen_univ,mem_univ _,
    (hf.comp (contDiff_snd.comp (bwd_smooth a))).contDiffOn,fun z hz _ => ?_⟩
  rw [bwd_chart hz]
  rfl

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S)

/-- The metric `g(r)` of a slice as a field of forms on `ℝ³`. -/
def form (r : W.J) (x : Space) : Form Space :=
  CoordinateDensity.form (d := 3) (D.g (D.time W r)) x

theorem form_metric (r : W.J) : Chart.IsMetricOn (D.form W r) univ :=
  CoordinateDensity.metric_on (d := 3) (D.riemannian (D.time W r))

theorem form_smooth (r : W.J) : ContDiff ℝ ∞ (D.form W r) :=
  contDiffOn_univ.mp (D.form_metric W r).smooth

theorem form_positive (r : W.J) (x : Space) : Positive (D.form W r x) :=
  ⟨fun u v => (D.riemannian (D.time W r)).symm x u v,
    fun v hv => (D.riemannian (D.time W r)).positive x v hv⟩

/-- The Riemannian volume of a slice in the coordinates. -/
theorem volume_form (r : W.J) : leafVolume (D.form W r) = D.μ (D.time W r) := by
  have h := D.riemannian (D.time W r)
  have hd : (fun x => ENNReal.ofReal (Restart.Completed.density (D.form W r x))) =
      fun x => ENNReal.ofReal (CoordinateDensity.density (d := 3) (D.g (D.time W r)) x) :=
    funext fun x => congrArg ENNReal.ofReal (CoordinateDensity.density_eq (d := 3) h x).symm
  rw [leafVolume,hd]
  exact (CoordinateDensity.volume_eq (d := 3) h).symm

/-- The spatial frame vectors in the coordinates of the slice. -/
def leg (i : Fin 3) (q : W.J × Space) : Space := (dι q ((D.setting W).e i.succ q)).2

theorem frame_coordinate (i : Fin 3) (q : W.J × Space) :
    (D.setting W).e i.succ q = coordinate (0,D.leg W i q) q := by
  apply (incl_invertible q).injective
  have h₁ : (dι q ((D.setting W).e i.succ q)).1 = 0 :=
    (clock_deriv q _).symm.trans ((D.setting W).e_clock i q)
  have h₂ : dι q ((D.setting W).e i.succ q) = (0,D.leg W i q) := Prod.ext h₁ rfl
  exact h₂.trans (dι_coordinate (0,D.leg W i q) q).symm

theorem leg_pair (i j : Fin 3) (q : W.J × Space) :
    D.form W q.1 q.2 (D.leg W i q) (D.leg W j q) = if i = j then 1 else 0 := by
  have h := (D.setting W).gram q i.succ j.succ
  rw [D.frame_coordinate W i q,D.frame_coordinate W j q,D.metric_form W,dι_coordinate,
    dι_coordinate,mul_zero,zero_add,Connection.sign_succ] at h
  simp only [Fin.succ_inj] at h
  exact h

/-- The spatial frame as an orthonormal basis of the slice. -/
theorem exists_legs (q : W.J × Space) : ∃ b : Basis (Fin 3) ℝ Space,
    (∀ i, b i = D.leg W i q) ∧ Observer.OrthoFrame (D.form W q.1 q.2).toBilinForm b := by
  have hl : LinearIndependent ℝ fun i => D.leg W i q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg (fun v => D.form W q.1 q.2 v (D.leg W j q)) hc
    simp only [map_sum,map_smul,sum_apply,smul_apply,D.leg_pair W,smul_eq_mul,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,map_zero,zero_apply] at h
    exact h
  have hb (i) : basisOfLinearIndependentOfCardEqFinrank hl (by simp) i = D.leg W i q := by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨_,hb,fun i j => ?_⟩
  rw [hb,hb]
  exact D.leg_pair W i j q

variable {f : W.J × Space → ℝ}

/-- The frame derivatives are the values of the differential of the restriction to the slice. -/
theorem d_slice (hf : SmoothScalar A f) (r : W.J) (x : Space) (i : Fin 3) :
    (D.setting W).d f (r,x) i = fderiv ℝ (fun y => f (r,y)) x (D.leg W i (r,x)) := by
  have h := slice_scalar_deriv hf r x (D.leg W i (r,x))
  have he : (D.setting W).d f (r,x) i = mvfderiv A f (r,x) (coordinate (0,D.leg W i (r,x)) (r,x)) :=
    congrArg (mvfderiv A f (r,x)) (D.frame_coordinate W i (r,x))
  have hf' : mvfderiv S₃ (fun y : Space => f (r,y)) x = fderiv ℝ (fun y : Space => f (r,y)) x :=
    mfderiv_eq_fderiv
  exact he.trans (h.symm.trans (congrArg (fun L : Space →L[ℝ] ℝ => L (D.leg W i (r,x))) hf'))

/-- The square-sum length of the frame derivatives is the metric length of the differential. -/
theorem gradLen_slice (hf : SmoothScalar A f) (r : W.J) (x : Space) :
    gradLen (D.setting W) f (r,x) = length (D.form W r x) (fderiv ℝ (fun y => f (r,y)) x) := by
  obtain ⟨b,hb,ho⟩ := D.exists_legs W (r,x)
  refine congrArg Real.sqrt ((Finset.sum_congr rfl fun i _ => ?_).trans (pair_frame ho _ _).symm)
  rw [hb,D.d_slice W hf,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

end Framed
end Curvature.ProductSlab
