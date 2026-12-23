import Curvature.Optical.MassiveShear.Differentiation.Identify

/-!
# Reality of the fields `X` and `iV`

For `st:a19-massive-shear:differentiation`. The conjugate linear map `J₀(X,V) = (conj X,-conj V)`
anticommutes with the shifted block, which is real and off-diagonal, and `J₀F_τ = -F_τ`. Uniqueness
of the solution gives `J₀U = U`, so the components of `X` and of `iV` are real.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere)
open Heat.Parameter (Time)
open Massive (Coordinates Plane W₂ block₂ contract₂ div₂ div₂Star div₂_apply div₂Star_apply stf
  stfProject_fixed)
open Sharp (X)
open Sobolev (Gradient)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-- The map `J₀(X,V) = (conj X,-conj V)` on the fibre. -/
def mirror (c : W₂) : W₂ := fibreOf (WithLp.toLp 2 fun w => conj (c.ofLp.1.val w),
  WithLp.toLp 2 fun i => -conj (c.ofLp.2 i))

theorem mirror_covector (c : W₂) (i : Fin 2) : (mirror c).ofLp.2 i = -conj (c.ofLp.2 i) := rfl

theorem mirror_tensor (c : W₂) (i j : Fin 2) :
    (mirror c).ofLp.1.val ![i,j] = conj (c.ofLp.1.val ![i,j]) := by
  let u : Hodge.Components ℂ 2 := WithLp.toLp 2 fun w => conj (c.ofLp.1.val w)
  have hu : u ∈ stf ℂ := by
    refine ⟨fun i j => ?_,?_⟩
    · exact congrArg conj (c.ofLp.1.property.1 i j)
    · have h₁ := congrArg conj c.ofLp.1.property.2
      rw [map_sum,map_zero] at h₁
      exact h₁
  change (Massive.stfProject ℂ u) ![i,j] = _
  rw [stfProject_fixed ℂ hu]

theorem mirror_add (c c' : W₂) : mirror (c + c') = mirror c + mirror c' := by
  refine fibre_ext (fun i j => ?_) fun i => ?_
  · change _ = (mirror c).ofLp.1.val ![i,j] + (mirror c').ofLp.1.val ![i,j]
    rw [mirror_tensor,mirror_tensor,mirror_tensor,← map_add]
    rfl
  · change _ = (mirror c).ofLp.2 i + (mirror c').ofLp.2 i
    rw [mirror_covector,mirror_covector,mirror_covector,← neg_add,← map_add]
    rfl

theorem mirror_shift (c : W₂) : Complex.I • mirror c = -mirror (Complex.I • c) := by
  refine fibre_ext (fun i j => ?_) fun i => ?_
  · change Complex.I * (mirror c).ofLp.1.val ![i,j] = -(mirror (Complex.I • c)).ofLp.1.val ![i,j]
    rw [mirror_tensor,mirror_tensor]
    change _ = -conj (Complex.I * c.ofLp.1.val ![i,j])
    rw [map_mul,Complex.conj_I]
    ring
  · change Complex.I * (mirror c).ofLp.2 i = -(mirror (Complex.I • c)).ofLp.2 i
    rw [mirror_covector,mirror_covector]
    change _ = -(-conj (Complex.I * c.ofLp.2 i))
    rw [map_mul,Complex.conj_I]
    ring

/-- The contraction of the block is real and off-diagonal. -/
theorem mirror_contract (g : Gradient 2 W₂) :
    contract₂ (WithLp.toLp 2 fun i => mirror (g i)) = -mirror (contract₂ g) := by
  have k₁ (g : Gradient 2 W₂) (a b : Fin 2) : (contract₂ g).ofLp.1.val ![a,b] =
      (√2 : ℝ) • (div₂Star g).val ![a,b] := rfl
  have k₂ (g : Gradient 2 W₂) (a : Fin 2) : (contract₂ g).ofLp.2 a = (√2 : ℝ) • div₂ g a := rfl
  refine fibre_ext (fun i j => ?_) fun j => ?_
  · change _ = -(mirror (contract₂ g)).ofLp.1.val ![i,j]
    rw [mirror_tensor]
    simp only [k₁,div₂Star_apply]
    change (√2 : ℝ) • -((-conj ((g i).ofLp.2 j) + -conj ((g j).ofLp.2 i) -
      (if i = j then ∑ a, -conj ((g a).ofLp.2 a) else 0)) / 2) = _
    simp only [Complex.real_smul,map_mul,map_neg,map_div₀,map_sub,map_add,Complex.conj_ofReal,
      map_ofNat,apply_ite (starRingEnd ℂ),map_zero,Fin.sum_univ_two]
    split_ifs <;> ring
  · change _ = -(mirror (contract₂ g)).ofLp.2 j
    rw [mirror_covector]
    simp only [k₂,div₂_apply]
    change (√2 : ℝ) • ∑ i, (mirror (g i)).ofLp.1.val ![i,j] = _
    simp only [mirror_tensor,Complex.real_smul,map_mul,Complex.conj_ofReal,map_sum,neg_neg]

section Derivatives

variable {u : X → W₂} {x : X}

theorem mirror_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun y => mirror (u y) := by
  have h₁ := entry_contDiffOn (contDiffOn_univ.mpr hu)
  have h₂ (w : Sharp.Frame.Word 2) : w = ![w 0,w 1] := by funext a; fin_cases a <;> rfl
  refine contDiffOn_univ.mp (fibreOf_contDiffOn (fun w => ?_) fun i => ?_)
  · rw [h₂ w]
    exact Complex.conjCLE.contDiff.comp_contDiffOn (h₁.1 _ _)
  · exact (Complex.conjCLE.contDiff.comp_contDiffOn (h₁.2 i)).neg

private theorem conj_deriv {f : X → ℂ} (hf : DifferentiableAt ℝ f x) (v : X) :
    fderiv ℝ (fun y => conj (f y)) x v = conj (fderiv ℝ f x v) :=
  DFunLike.congr_fun (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    hf.hasFDerivAt).fderiv v

/-- The covariant gradient commutes with the conjugation. -/
theorem grad_mirror (L : Coordinates) (hu : ContDiff ℝ ∞ u) (i : Fin 2) :
    block₂.grad L (fun y => mirror (u y)) x i = mirror (block₂.grad L u x i) := by
  have hd := (hu.differentiable (by simp)) x
  have hd' := ((mirror_smooth hu).differentiable (by simp)) x
  have he := entry_contDiffOn (contDiffOn_univ.mpr hu)
  refine fibre_ext (fun a c => ?_) fun a => ?_
  · have h₁ : DifferentiableAt ℝ (fun z => (u z).ofLp.1.val ![a,c]) x :=
      ((contDiffOn_univ.mp (he.1 a c)).differentiable (by simp)) x
    have h₂ : (fun z => (mirror (u z)).ofLp.1.val ![a,c]) =
        fun z => conj ((u z).ofLp.1.val ![a,c]) := funext fun z => mirror_tensor _ _ _
    rw [grad_tensor L hd',mirror_tensor,grad_tensor L hd,h₂,conj_deriv h₁]
    simp only [mirror_tensor,map_sub,map_add,map_sum,Complex.real_smul,map_mul,
      Complex.conj_ofReal]
  · have h₁ : DifferentiableAt ℝ (fun z => (u z).ofLp.2 a) x :=
      ((contDiffOn_univ.mp (he.2 a)).differentiable (by simp)) x
    have h₂ : fderiv ℝ (fun z => (mirror (u z)).ofLp.2 a) x (L.e x i) =
        -conj (fderiv ℝ (fun z => (u z).ofLp.2 a) x (L.e x i)) := by
      rw [← conj_deriv h₁]
      exact DFunLike.congr_fun (fderiv_fun_neg (f := fun z => conj ((u z).ofLp.2 a))) _
    rw [grad_covector L hd',mirror_covector,grad_covector L hd,h₂]
    simp only [mirror_covector,map_sub,map_sum,Complex.real_smul,map_mul,Complex.conj_ofReal,
      mul_neg,Finset.sum_neg_distrib]
    ring

/-- The shifted expression anticommutes with the conjugation. -/
theorem shifted_mirror (L : Plane) (hu : ContDiff ℝ ∞ u) :
    shifted L (fun y => mirror (u y)) x = -mirror (shifted L u x) := by
  have h₁ : block₂.expr L (fun y => mirror (u y)) x = -mirror (block₂.expr L u x) := by
    have h₂ : block₂.grad L (fun y => mirror (u y)) x =
        WithLp.toLp 2 fun i => mirror (block₂.grad L u x i) :=
      PiLp.ext fun i => grad_mirror L.coordinates hu i
    change contract₂ (block₂.grad L (fun y => mirror (u y)) x) = _
    rw [h₂]
    exact mirror_contract _
  change block₂.expr L (fun y => mirror (u y)) x + Complex.I • mirror (u x) =
    -mirror (block₂.expr L u x + Complex.I • u x)
  rw [h₁,mirror_shift,mirror_add,neg_add]

end Derivatives

/-- The fields `X` and `iV` of a fixed point of the conjugation are real. -/
theorem mirror_fixed {c : W₂} (h : mirror c = c) :
    (∀ i j, (((c.ofLp.1.val ![i,j]).re : ℝ) : ℂ) = c.ofLp.1.val ![i,j]) ∧
      ∀ i, -Complex.I * (((Complex.I * c.ofLp.2 i).re : ℝ) : ℂ) = c.ofLp.2 i := by
  refine ⟨fun i j => ?_,fun i => ?_⟩
  · have h₁ := mirror_tensor c i j
    rw [h] at h₁
    exact (Complex.conj_eq_iff_re.mp h₁.symm)
  · have h₁ := mirror_covector c i
    rw [h] at h₁
    have h₂ : conj (Complex.I * c.ofLp.2 i) = Complex.I * c.ofLp.2 i := by
      rw [map_mul,Complex.conj_I]
      nth_rw 2 [h₁]
      ring
    rw [Complex.conj_eq_iff_re.mp h₂,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

end Curvature.Optical.MassiveShear
