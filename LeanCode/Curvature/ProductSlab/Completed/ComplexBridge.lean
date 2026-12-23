import Curvature.ProductSlab.Completed.WaveBridge
import Curvature.ProductSlab.Completed.CompactEstimates

/-!
# Lengths of a complex field on the chart in coordinates

For `st:fd160-1:path-limit`. For a complex function f which is smooth on the closed strip, the
Hermitian lengths of the frame derivatives of `f` on the window are the metric lengths of the
coordinate differentials of its slices, of the slices of `n⁻¹∂_tf` and of the wave operator, and of
the covariant Hessian of its slices.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal Matrix Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (Form)
open Optical.NormalizedPhase.Interval
open Restart.Completed (Positive length length₂ pair_frame pair₂_frame covariant)
open Restart.Completed.Background (hessian hessian_component)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Parts

variable {B : Form Space} {u : Space → ℂ} {x : Space}

theorem fderiv_parts (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun y => (u y).re) x = Complex.reCLM.comp (fderiv ℝ u x) ∧
      fderiv ℝ (fun y => (u y).im) x = Complex.imCLM.comp (fderiv ℝ u x) :=
  ⟨(Complex.reCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv,
    (Complex.imCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv⟩

theorem length_parts (hB : Positive B) (hu : DifferentiableAt ℝ u x) :
    √(length B (fderiv ℝ (fun y => (u y).re) x) ^ 2 +
      length B (fderiv ℝ (fun y => (u y).im) x) ^ 2) = length B (fderiv ℝ u x) := by
  rw [(fderiv_parts hu).1,(fderiv_parts hu).2,← length_complex hB]
  exact Real.sqrt_sq (Real.sqrt_nonneg _)

/-- The squared length of a tensor of rank two in an orthonormal frame. -/
theorem length₂_frame {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {b : Basis (Fin 3) ℝ Space} (hb : Observer.OrthoFrame B.toBilinForm b)
    (P : Space →L[ℝ] Space →L[ℝ] F) : length₂ B P = √(∑ i, ∑ j, ‖P (b i) (b j)‖ ^ 2) := by
  refine congrArg Real.sqrt ((pair₂_frame hb _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [pair_frame hb]
  exact Finset.sum_congr rfl fun j _ => real_inner_self_eq_norm_sq _

theorem hessian_parts {G : Space → Form Space} (hB : Positive (G x)) (hu : ContDiff ℝ ∞ u) :
    √(length₂ (G x) (hessian G (fun y => (u y).re) x) ^ 2 +
      length₂ (G x) (hessian G (fun y => (u y).im) x) ^ 2) = length₂ (G x) (hessian G u x) := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  have hd {v : Space → ℂ} (hv : ContDiff ℝ ∞ v) :
      ContDiffOn ℝ 2 v (⊤ : TopologicalSpace.Opens Space) :=
    contDiffOn_univ.mpr (contDiff_infty.mp hv 2)
  have hr {v : Space → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiffOn ℝ 2 v
      (⊤ : TopologicalSpace.Opens Space) := contDiffOn_univ.mpr (contDiff_infty.mp hv 2)
  have h₁ (i j : Fin 3) : hessian G (fun y => (u y).re) x (b i) (b j) =
      (hessian G u x (b i) (b j)).re :=
    (hessian_component (hr (Complex.reCLM.contDiff.comp hu)) (mem_univ x)
      (ContinuousLinearMap.id ℝ ℝ) _ _).trans
        (hessian_component (hd hu) (mem_univ x) Complex.reCLM _ _).symm
  have h₂ (i j : Fin 3) : hessian G (fun y => (u y).im) x (b i) (b j) =
      (hessian G u x (b i) (b j)).im :=
    (hessian_component (hr (Complex.imCLM.contDiff.comp hu)) (mem_univ x)
      (ContinuousLinearMap.id ℝ ℝ) _ _).trans
        (hessian_component (hd hu) (mem_univ x) Complex.imCLM _ _).symm
  rw [length₂_frame hb,length₂_frame hb,length₂_frame hb,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),← Finset.sum_add_distrib]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h₁,h₂,Complex.sq_norm,Complex.normSq_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

end Parts

variable {S : ℝ} {D : Framed S} {W : Window S} {lam K : ℝ} {f : ℝ × Space → ℂ}

namespace Framed

section Lengths

variable (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) (r : W.J) (x : Space)
include hf

theorem strip_parts : ContDiffOn ℝ ∞ (fun p => (f p).re) (strip W.a W.b) ∧
    ContDiffOn ℝ ∞ (fun p => (f p).im) (strip W.a W.b) :=
  ⟨Complex.reCLM.contDiff.comp_contDiffOn hf,Complex.imCLM.contDiff.comp_contDiffOn hf⟩

theorem strip_slice : ContDiff ℝ ∞ fun y => f (r,y) :=
  Restart.Completed.slice_smooth (f := fun t x => f (t,x)) hf r.2

variable (D) in
theorem herm_grad : herm (gradLen (D.setting W)) (f ∘ incl : W.J × Space → ℂ) (r,x) =
    length (D.leaf r x) (fderiv ℝ (fun y => f (r,y)) x) := by
  rw [D.leaf_eq W r]
  refine Eq.trans ?_ (length_parts (D.form_positive W r x)
    ((strip_slice hf r).differentiable (by simp) x))
  exact congrArg₂ (fun u v : ℝ => √(u ^ 2 + v ^ 2))
    (D.gradLen_slice W (strip_scalar (strip_parts hf).1) r x)
    (D.gradLen_slice W (strip_scalar (strip_parts hf).2) r x)

variable (D) in
theorem herm_hess : herm (hessLen (D.setting W)) (f ∘ incl : W.J × Space → ℂ) (r,x) =
    length₂ (D.leaf r x) (hessian (D.leaf r) (fun y => f (r,y)) x) := by
  rw [D.leaf_eq W r]
  refine Eq.trans ?_ (hessian_parts (D.form_positive W r x) (strip_slice hf r))
  exact congrArg₂ (fun u v : ℝ => √(u ^ 2 + v ^ 2))
    (D.hessLen_slice W (strip_scalar (strip_parts hf).1) r x)
    (D.hessLen_slice W (strip_scalar (strip_parts hf).2) r x)

variable (hc : D.Cut W lam K)
include hc

/-- The normal derivatives of the two parts. -/
theorem Cut.T_parts : (D.setting W).T (fun q : W.J × Space => (f (incl q)).re) =
      (fun p => (hc.normal.vel f p).re) ∘ incl ∧
    (D.setting W).T (fun q : W.J × Space => (f (incl q)).im) =
      (fun p => (hc.normal.vel f p).im) ∘ incl := by
  have hd : DifferentiableOn ℝ f (part W.a W.b univ) :=
    (hf.mono inter_subset_left).differentiableOn (by simp)
  constructor <;> funext ⟨s,y⟩
  · refine (D.T_incl W (strip_parts hf).1 s y).trans ?_
    have h := timeD_clm W.lt isOpen_univ (p := ((s:ℝ),y)) ⟨⟨s.2,mem_univ y⟩,mem_univ _⟩ hd
      Complex.reCLM
    exact (congrArg _ h).trans (map_smul Complex.reCLM (D.lapseAt (s,y))⁻¹ _).symm
  · refine (D.T_incl W (strip_parts hf).2 s y).trans ?_
    have h := timeD_clm W.lt isOpen_univ (p := ((s:ℝ),y)) ⟨⟨s.2,mem_univ y⟩,mem_univ _⟩ hd
      Complex.imCLM
    exact (congrArg _ h).trans (map_smul Complex.imCLM (D.lapseAt (s,y))⁻¹ _).symm

theorem Cut.herm_time (q : W.J × Space) :
    herm (timeLen (D.setting W)) (f ∘ incl : W.J × Space → ℂ) q = ‖hc.normal.vel f (incl q)‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine congrArg₂ (fun u v : ℝ => √(u + v)) ?_ ?_
  · exact (sq_abs _).trans (congrArg (· ^ 2) (congrFun (hc.T_parts hf).1 q))
  · exact (sq_abs _).trans (congrArg (· ^ 2) (congrFun (hc.T_parts hf).2 q))

theorem Cut.vel_smooth : ContDiffOn ℝ ∞ (hc.normal.vel f) (strip W.a W.b) := by
  have h₁ : ContDiffOn ℝ ∞ (timeD W.a W.b f) (strip W.a W.b) :=
    (smooth_timeD W.lt isOpen_univ (hf.mono inter_subset_left)).mono fun p hp => ⟨hp,mem_univ p⟩
  exact (hc.normal.smooth_n.inv fun p hp => (hc.normal.n_pos hp).ne').smul h₁

theorem Cut.herm_gradTime : herm (fun f => gradLen (D.setting W) ((D.setting W).T f))
    (f ∘ incl : W.J × Space → ℂ) (r,x) =
      length (D.leaf r x) (fderiv ℝ (fun y => hc.normal.vel f (r,y)) x) := by
  refine Eq.trans ?_ (D.herm_grad (hc.vel_smooth hf) r x)
  exact congrArg₂ (fun u v : W.J × Space → ℝ => √(gradLen (D.setting W) u (r,x) ^ 2 +
    gradLen (D.setting W) v (r,x) ^ 2)) (hc.T_parts hf).1 (hc.T_parts hf).2

/-- The wave operator of the chart is the coordinate operator, for complex functions. -/
theorem Cut.complexBox_incl (q : W.J × Space) :
    complexBox (D.setting W) (f ∘ incl) q = hc.normal.wave f (incl q) := by
  have hp : incl q ∈ part W.a W.b univ := ⟨⟨q.1.2,mem_univ _⟩,mem_univ _⟩
  have hu : ContDiffOn ℝ ∞ f (part W.a W.b univ) := hf.mono inter_subset_left
  refine Complex.ext ?_ ?_
  · exact (hc.box_incl (strip_parts hf).1 q).trans
      (hc.normal.wave_clm isOpen_univ hu hp Complex.reCLM)
  · exact (hc.box_incl (strip_parts hf).2 q).trans
      (hc.normal.wave_clm isOpen_univ hu hp Complex.imCLM)

theorem Cut.herm_box (q : W.J × Space) :
    herm (boxLen (D.setting W)) (f ∘ incl : W.J × Space → ℂ) q = ‖hc.normal.wave f (incl q)‖ := by
  rw [← complexBox_norm,hc.complexBox_incl hf]

theorem Cut.herm_gradBox : herm (fun f => gradLen (D.setting W) ((D.setting W).box f))
    (f ∘ incl : W.J × Space → ℂ) (r,x) =
      length (D.leaf r x) (fderiv ℝ (fun y => hc.normal.wave f (r,y)) x) := by
  have hw : ContDiffOn ℝ ∞ (hc.normal.wave f) (strip W.a W.b) :=
    (hc.normal.smooth_wave isOpen_univ (hf.mono inter_subset_left)).mono fun p hp =>
      ⟨hp,mem_univ p⟩
  refine Eq.trans ?_ (D.herm_grad hw r x)
  have h₁ : (D.setting W).box (fun q : W.J × Space => (f (incl q)).re) =
      (fun p => (hc.normal.wave f p).re) ∘ incl :=
    funext fun q => congrArg Complex.re (hc.complexBox_incl hf q)
  have h₂ : (D.setting W).box (fun q : W.J × Space => (f (incl q)).im) =
      (fun p => (hc.normal.wave f p).im) ∘ incl :=
    funext fun q => congrArg Complex.im (hc.complexBox_incl hf q)
  exact congrArg₂ (fun u v : W.J × Space → ℝ => √(gradLen (D.setting W) u (r,x) ^ 2 +
    gradLen (D.setting W) v (r,x) ^ 2)) h₁ h₂

end Lengths

end Framed
end Curvature.ProductSlab
