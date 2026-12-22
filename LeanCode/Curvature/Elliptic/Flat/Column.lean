import Curvature.Elliptic.Flat.Potential

/-!
# The divergence source on compact smooth fields

Second part of Lemma `st:fd172-1:flat-source`. Each component of the input gives one
column of a Hessian of a Newton potential. The strong bound of the full array therefore
costs one factor for every component.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Elliptic.Flat
open CZ
open Sobolev (axis)

theorem potential_ofReal (f : X → ℝ) :
    potential (fun y => (f y : ℂ)) = fun x => ((potential f x : ℝ) : ℂ) := by
  funext x
  simp only [potential,convolve]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp

theorem D_ofReal {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 3) :
    D i (fun x => (u x : ℂ)) = fun x => ((D i u x : ℝ) : ℂ) := by
  funext x
  exact DFunLike.congr_fun
    ((Complex.ofRealCLM.hasFDerivAt (x := u x)).comp x (hu.differentiable (by simp) x).hasFDerivAt).fderiv
    (axis i)

/-- The column of the Hessian of a potential, as a gradient field. -/
def column (a : Fin 3) (f : X → ℝ) : Field := grad (D a (potential f))

variable {p : ℝ}

theorem hessian_bound (hp : 1 < p) {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    eLpNorm (hessian (potential f)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C p) * eLpNorm f (ENNReal.ofReal p) volume := by
  letI := fact_one hp
  have hm : MemLp f (ENNReal.ofReal p) volume := hf.continuous.memLp_of_hasCompactSupport hk
  have he : pack (fun i j => Tlp hp i j (hm.toLp f)) =ᵐ[volume] hessian (potential f) := by
    have h (i j : Fin 3) : ⇑(Tlp hp i j (hm.toLp f)) =ᵐ[volume] D i (D j (potential f)) :=
      (Tlp_ae hp i j _ _ (hm.coeFn_toLp.trans (testClass_ae hf hk).symm)).trans (T_represents i j hf hk)
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
    exact PiLp.ext fun k => hx k.1 k.2
  rw [← eLpNorm_congr_ae he,← Lp.enorm_toLp hm]
  exact Tlp_bound hp _

theorem column_bound (hp : 1 < p) (a : Fin 3) {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) : eLpNorm (column a f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hf' : ContDiff ℝ ∞ (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hk' : HasCompactSupport (fun x => (f x : ℂ)) := hk.comp_left Complex.ofReal_zero
  have hu := potential_smooth hf hk
  have he : eLpNorm (fun x => (f x : ℂ)) (ENNReal.ofReal p) volume =
      eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => Complex.norm_real _)
  refine (eLpNorm_mono fun x => ?_).trans ((hessian_bound hp hf' hk').trans_eq (by rw [he]))
  have hd (i j : Fin 3) : D i (D j (potential fun y => (f y : ℂ))) x =
      ((D i (D j (potential f)) x : ℝ) : ℂ) := by
    rw [potential_ofReal,D_ofReal hu,D_ofReal (D_smooth j hu)]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hessian,pack_sq,EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun j => ‖D i (D j (potential fun y => (f y : ℂ))) x‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ a))
  rw [hd,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

section Field

/-- The classical divergence. -/
def divergence (B : Field) (x : X) : ℝ := ∑ a, D a (fun y => B y a) x

/-- The sum of derivatives of the component potentials. -/
def fieldPotential (B : Field) (x : X) : ℝ := ∑ a, D a (potential fun y => B y a) x

/-- The divergence source on a compact smooth field. -/
def field (B : Field) : Field := grad (fieldPotential B)

variable {B : Field} (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B)
include hB

theorem component_smooth (a : Fin 3) : ContDiff ℝ ∞ fun y => B y a :=
  (EuclideanSpace.proj a : X →L[ℝ] ℝ).contDiff.comp hB

include hk
omit hB in
theorem component_support (a : Fin 3) : HasCompactSupport fun y => B y a :=
  hk.comp_left (g := fun v : X => v a) rfl

theorem fieldPotential_smooth : ContDiff ℝ ∞ (fieldPotential B) :=
  ContDiff.sum fun a _ => D_smooth a (potential_smooth (component_smooth hB a) (component_support hk a))

omit hk in
theorem divergence_smooth : ContDiff ℝ ∞ (divergence B) :=
  ContDiff.sum fun a _ => D_smooth a (component_smooth hB a)

omit hB in
theorem divergence_support : HasCompactSupport (divergence B) := by
  have h (a : Fin 3) : HasCompactSupport (D a fun y => B y a) := D_support a (component_support hk a)
  have he : divergence B = fun x => D 0 (fun y => B y 0) x + D 1 (fun y => B y 1) x +
      D 2 (fun y => B y 2) x := by
    funext x
    rw [divergence,Fin.sum_univ_three]
  rw [he]
  exact ((h 0).add (h 1)).add (h 2)

/-- The potential of the divergence. -/
theorem fieldPotential_eq : fieldPotential B = potential (divergence B) := by
  funext x
  have h (a : Fin 3) := potential_directional (component_smooth hB a) (component_support hk a) [axis a] x
  have he : potential (divergence B) x = ∑ a, ∫ y, N y • D a (fun y => B y a) (x-y) := by
    simp only [potential,convolve,divergence,Finset.smul_sum]
    exact integral_finsetSum _ fun a _ => (h a).1
  rw [he]
  exact Finset.sum_congr rfl fun a _ => (h a).2

theorem laplacian_fieldPotential : laplacian (fieldPotential B) = divergence B := by
  rw [fieldPotential_eq hB hk]
  exact funext (laplacian_potential (divergence_smooth hB) (divergence_support hk))

theorem field_curl : CurlFree (field B) := grad_curl (fieldPotential_smooth hB hk)

theorem field_divergence : SameDivergence (field B) B := by
  intro φ hφ hc
  refine (grad_divergence (fieldPotential_smooth hB hk) φ hφ hc).trans ?_
  rw [laplacian_fieldPotential hB hk]
  have hi {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      Integrable (fun x => f x * g x) volume :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  simp only [divergence,Finset.sum_mul]
  rw [integral_finsetSum _ fun a _ => hi (D_smooth a (component_smooth hB a)) hφ hc,
    integral_finsetSum _ fun a _ => hi (component_smooth hB a) (D_smooth a hφ) (D_support a hc),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => (parts (component_smooth hB a) hφ hc a).symm

theorem field_eq : field B = fun x => ∑ a, column a (fun y => B y a) x := by
  funext x
  ext c
  have hs (a : Fin 3) := D_smooth a (potential_smooth (component_smooth hB a) (component_support hk a))
  have hd : HasFDerivAt (fieldPotential B)
      (∑ a, fderiv ℝ (D a (potential fun y => B y a)) x) x :=
    HasFDerivAt.fun_sum fun a _ => ((hs a).differentiable (by simp) x).hasFDerivAt
  have h := DFunLike.congr_fun hd.fderiv (axis c)
  rw [_root_.sum_apply] at h
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  exact h

theorem field_bound (hp : 1 < p) : eLpNorm (field B) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal (3 * C p) * eLpNorm B (ENNReal.ofReal p) volume := by
  have hC : 0 ≤ C p := zero_le_one.trans (one_le_C p)
  have hs (a : Fin 3) := D_smooth a (potential_smooth (component_smooth hB a) (component_support hk a))
  have he : field B = ∑ a, column a (fun y => B y a) := by
    rw [field_eq hB hk]
    funext x
    exact (Finset.sum_apply _ _ _).symm
  rw [he]
  refine (eLpNorm_sum_le (fun a _ => (grad_smooth (hs a)).continuous.aestronglyMeasurable)
    (ENNReal.one_le_ofReal.mpr hp.le)).trans ?_
  have hb (a : Fin 3) : eLpNorm (column a fun y => B y a) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C p) * eLpNorm B (ENNReal.ofReal p) volume :=
    (column_bound hp a (component_smooth hB a) (component_support hk a)).trans
      (mul_le_mul_right (eLpNorm_mono fun x => PiLp.norm_apply_le (B x) a) _)
  refine (Finset.sum_le_sum fun a _ => hb a).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.ofReal_mul zero_le_three,ENNReal.ofReal_ofNat,mul_assoc]
  rfl

end Field

end Curvature.Elliptic.Flat
