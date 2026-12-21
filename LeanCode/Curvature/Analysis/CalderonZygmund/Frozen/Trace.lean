import Curvature.Analysis.CalderonZygmund.Frozen.Action
import Curvature.Sobolev.WeakFourier

/-!
# Constant-coefficient contractions on the Fourier side

These identities use all nine entries of an ordered matrix, without
a symmetry assumption. They apply both to a Hessian and to the
derivative of a localized gradient.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.Frozen
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

def trace (A : Mat 3 ℝ) (W : Hessian) :=
  ∑ k, ∑ l, (A k l : ℂ) * W (k,l)

def curl (A : Mat 3 ℝ) (k j : Fin 3) (W : Hessian) :=
  ∑ l, (A k l : ℂ) * (W (l,j) - W (j,l))

theorem trace_bound (A : Mat 3 ℝ) (W : Hessian) : ‖trace A W‖ ≤ ‖A‖ * ‖W‖ := by
  let B : Mat 3 ℂ := Matrix.of fun i j => W (i,j)
  have he := contract_real_le A B
  rw [← matrixArray_norm B] at he
  simpa only [B,Matrix.of_apply,Complex.real_smul] using! he

theorem trace_add (A : Mat 3 ℝ) (W V : Hessian) :
    trace A (W+V) = trace A W + trace A V := by
  simp only [trace,PiLp.add_apply,mul_add,Finset.sum_add_distrib]

theorem trace_sub (A : Mat 3 ℝ) (W V : Hessian) :
    trace A (W-V) = trace A W - trace A V := by
  simp only [trace,PiLp.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem trace_mem (A : Mat 3 ℝ) {W : X → Hessian} {q : ℝ≥0∞} (hw : MemLp W q volume) :
    MemLp (fun x => trace A (W x)) q volume :=
  memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun l _ =>
    (hw.eval_piLp (k,l)).const_mul _

theorem curl_mem (A : Mat 3 ℝ) (k j : Fin 3) {W : X → Hessian} {q : ℝ≥0∞}
    (hw : MemLp W q volume) : MemLp (fun x => curl A k j (W x)) q volume :=
  memLp_finsetSum _ fun l _ => ((hw.eval_piLp (l,j)).sub (hw.eval_piLp (j,l))).const_mul _

theorem hat_sub {f g : X → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ⇑(hat (f-g)) =ᵐ[volume] fun ξ => hat f ξ - hat g ξ := by
  have he : asTwo (f-g) = asTwo f - asTwo g :=
    asTwo_eq_of_ae (hf.sub hg) ((Lp.coeFn_sub _ _).trans ((asTwo_ae hf).sub (asTwo_ae hg)))
  change (Lp.fourierTransformₗᵢ X ℂ (asTwo (f-g)) : L2) =ᵐ[volume] _
  rw [he,map_sub]
  exact Lp.coeFn_sub _ _

theorem hat_add {f g : X → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ⇑(hat (f+g)) =ᵐ[volume] fun ξ => hat f ξ + hat g ξ := by
  have he : asTwo (f+g) = asTwo f + asTwo g :=
    asTwo_eq_of_ae (hf.add hg) ((Lp.coeFn_add _ _).trans ((asTwo_ae hf).add (asTwo_ae hg)))
  change (Lp.fourierTransformₗᵢ X ℂ (asTwo (f+g)) : L2) =ᵐ[volume] _
  rw [he,map_add]
  exact Lp.coeFn_add _ _

theorem hat_const {f : X → ℂ} (hf : MemLp f 2 volume) (c : ℂ) :
    ⇑(hat (fun x => c*f x)) =ᵐ[volume] fun ξ => c * hat f ξ := by
  have he : asTwo (fun x => c*f x) = c • asTwo f :=
    asTwo_eq_of_ae (hf.const_mul c) ((Lp.coeFn_smul c _).trans ((asTwo_ae hf).const_smul _))
  change (Lp.fourierTransformₗᵢ X ℂ (asTwo _) : L2) =ᵐ[volume] _
  rw [he,map_smul]
  exact Lp.coeFn_smul _ _

theorem hat_sum {ι : Type*} [Fintype ι] {f : ι → X → ℂ} (hf : ∀ i, MemLp (f i) 2 volume) :
    ⇑(hat (fun x => ∑ i, f i x)) =ᵐ[volume] fun ξ => ∑ i, hat (f i) ξ := by
  have he : asTwo (fun x => ∑ i, f i x) = ∑ i, asTwo (f i) := by
    refine asTwo_eq_of_ae (memLp_finsetSum _ (fun i _ => hf i))
      ((Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_)
    filter_upwards [ae_all_iff.mpr fun i => asTwo_ae (hf i)] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  change (Lp.fourierTransformₗᵢ X ℂ (asTwo _) : L2) =ᵐ[volume] _
  rw [he,map_sum]
  exact Lp.coeFn_fun_finsetSum _ _

variable {W : X → Hessian}

def transformed (W : X → Hessian) (ξ : X) : Hessian :=
  WithLp.toLp 2 fun a => hat (fun x => W x a) ξ

theorem hat_trace (A : Mat 3 ℝ) (hw : MemLp W 2 volume) :
    ⇑(hat (fun x => trace A (W x))) =ᵐ[volume] fun ξ => trace A (transformed W ξ) := by
  let f (k l : Fin 3) (x : X) := (A k l : ℂ) * W x (k,l)
  have hf (k l) : MemLp (f k l) 2 volume := (hw.eval_piLp _).const_mul _
  have hs (k) := hat_sum (hf k)
  have hc (k l : Fin 3) := hat_const (hw.eval_piLp (k,l)) (A k l)
  refine (hat_sum (f := fun k x => ∑ l, f k l x)
    (fun k => memLp_finsetSum _ (fun l _ => hf k l))).trans ?_
  filter_upwards [ae_all_iff.mpr hs,ae_all_iff.mpr fun i => ae_all_iff.mpr (hc i)]
    with ξ h₁ h₂
  exact Finset.sum_congr rfl fun k _ => (h₁ k).trans (Finset.sum_congr rfl (fun l _ => h₂ k l))

theorem hat_curl (A : Mat 3 ℝ) (k j : Fin 3) (hw : MemLp W 2 volume) :
    ⇑(hat (fun x => curl A k j (W x))) =ᵐ[volume] fun ξ => curl A k j (transformed W ξ) := by
  let f (l : Fin 3) (x : X) := W x (l,j) - W x (j,l)
  have hf (l) : MemLp (f l) 2 volume := (hw.eval_piLp _).sub (hw.eval_piLp _)
  have hc (l) := hat_const (hf l) (A k l)
  have hs (l) := hat_sub (hw.eval_piLp (l,j)) (hw.eval_piLp (j,l))
  refine (hat_sum (f := fun l x => (A k l : ℂ) * f l x)
    (fun l => (hf l).const_mul _)).trans ?_
  filter_upwards [ae_all_iff.mpr hc,ae_all_iff.mpr hs] with ξ h₁ h₂
  exact Finset.sum_congr rfl fun l _ => (h₁ l).trans (congrArg ((A k l : ℂ) * ·) (h₂ l))

end Curvature.Elliptic.CZ.Frozen
