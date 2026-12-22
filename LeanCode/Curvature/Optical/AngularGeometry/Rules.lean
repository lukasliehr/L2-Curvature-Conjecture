import Curvature.Optical.AngularGeometry.Patch
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Product rules for the two derivatives

The sum, product and finite sum rules of part (2) of
`st:first-angular:broad-transfer:background` for spacetime derivatives within the
slab and for angular derivatives at a fixed spacetime point. All factors depend
jointly smoothly on both.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.Patch

variable {V Θ F G H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Patch V Θ} {q : V × Θ} (ϑ : Θ) {f f' : V × Θ → F} {a c : V × Θ → ℝ}

theorem Smooth.add (hf : P.Smooth f) (hf' : P.Smooth f') : P.Smooth (fun q => f q + f' q) :=
  ContDiffOn.add hf hf'

theorem Smooth.sub (hf : P.Smooth f) (hf' : P.Smooth f') : P.Smooth (fun q => f q - f' q) :=
  ContDiffOn.sub hf hf'

theorem Smooth.neg (hf : P.Smooth f) : P.Smooth (fun q => -f q) := ContDiffOn.neg hf

theorem Smooth.smul (ha : P.Smooth a) (hf : P.Smooth f) : P.Smooth (fun q => a q • f q) :=
  ContDiffOn.smul ha hf

theorem Smooth.mul (ha : P.Smooth a) (hc : P.Smooth c) : P.Smooth (fun q => a q * c q) :=
  ContDiffOn.mul ha hc

theorem Smooth.inv (ha : P.Smooth a) (h : ∀ q ∈ P.R, a q ≠ 0) : P.Smooth (fun q => (a q)⁻¹) :=
  ContDiffOn.inv ha h

theorem Smooth.log (ha : P.Smooth a) (h : ∀ q ∈ P.R, a q ≠ 0) :
    P.Smooth (fun q => Real.log (a q)) := ContDiffOn.log ha h

theorem Smooth.map {L : F → G} (hL : ContDiff ℝ ∞ L) (hf : P.Smooth f) :
    P.Smooth (fun q => L (f q)) := hL.comp_contDiffOn hf

theorem Smooth.clm (L : F →L[ℝ] G) (hf : P.Smooth f) : P.Smooth (fun q => L (f q)) :=
  ContDiffOn.continuousLinearMap_comp L hf

theorem Smooth.sum {ι : Type*} {s : Finset ι} {φ : ι → V × Θ → F}
    (h : ∀ i ∈ s, P.Smooth (φ i)) : P.Smooth (fun q => ∑ i ∈ s, φ i q) := ContDiffOn.sum h

section
variable {A : V × Θ → F →L[ℝ] G} {C : V × Θ → G →L[ℝ] H} {v : V × Θ → F}

theorem Smooth.apply (hA : P.Smooth A) (hv : P.Smooth v) : P.Smooth (fun q => A q (v q)) :=
  ContDiffOn.clm_apply hA hv

theorem Smooth.comp (hC : P.Smooth C) (hA : P.Smooth A) : P.Smooth (fun q => (C q).comp (A q)) :=
  ContDiffOn.clm_comp hC hA

theorem Smooth.smulRight {a : V × Θ → F →L[ℝ] ℝ} {v : V × Θ → G} (ha : P.Smooth a)
    (hv : P.Smooth v) : P.Smooth (fun q => (a q).smulRight (v q)) := ContDiffOn.smulRight ha hv

theorem Smooth.flip {B : V × Θ → F →L[ℝ] G →L[ℝ] H} (hB : P.Smooth B) :
    P.Smooth (fun q => (B q).flip) := by
  have h : ContDiff ℝ ∞ (ContinuousLinearMap.flipₗᵢ ℝ F G H) := LinearIsometryEquiv.contDiff _
  exact h.comp_contDiffOn hB

theorem Smooth.at (hA : P.Smooth A) (v : F) : P.Smooth (fun q => A q v) :=
  hA.apply (.const v)

variable {B : V × Θ → F →L[ℝ] G →L[ℝ] H} {w : V × Θ → G}

theorem Smooth.apply₂ (hB : P.Smooth B) (hv : P.Smooth v) (hw : P.Smooth w) :
    P.Smooth (fun q => B q (v q) (w q)) := (hB.apply hv).apply hw

/-! ### Spacetime derivatives -/

theorem D_const (y : F) (q : V × Θ) : P.D (fun _ => y) q = 0 := by
  simp [D]

theorem D_eq_of {φ : V →L[ℝ] F} (hq : q ∈ P.R)
    (h : HasFDerivWithinAt (fun z => f (z,q.2)) φ P.S q.1) : P.D f q = φ :=
  h.fderivWithin (P.unique _ hq.1.1)

theorem D_add (hf : P.Smooth f) (hf' : P.Smooth f') (hq : q ∈ P.R) :
    P.D (fun q => f q + f' q) q = P.D f q + P.D f' q :=
  D_eq_of hq ((hf.hasD hq).add (hf'.hasD hq))

theorem D_sub (hf : P.Smooth f) (hf' : P.Smooth f') (hq : q ∈ P.R) :
    P.D (fun q => f q - f' q) q = P.D f q - P.D f' q :=
  D_eq_of hq ((hf.hasD hq).sub (hf'.hasD hq))

theorem D_neg (hf : P.Smooth f) (hq : q ∈ P.R) : P.D (fun q => -f q) q = -P.D f q :=
  D_eq_of hq (hf.hasD hq).neg

theorem D_smul (ha : P.Smooth a) (hf : P.Smooth f) (hq : q ∈ P.R) (X : V) :
    P.D (fun q => a q • f q) q X = P.D a q X • f q + a q • P.D f q X := by
  rw [D_eq_of hq ((ha.hasD hq).smul (hf.hasD hq))]
  simp [add_comm]

theorem D_mul (ha : P.Smooth a) (hc : P.Smooth c) (hq : q ∈ P.R) (X : V) :
    P.D (fun q => a q * c q) q X = P.D a q X * c q + a q * P.D c q X :=
  D_smul ha hc hq X

theorem D_apply (hA : P.Smooth A) (hv : P.Smooth v) (hq : q ∈ P.R) (X : V) :
    P.D (fun q => A q (v q)) q X = P.D A q X (v q) + A q (P.D v q X) := by
  rw [D_eq_of hq ((hA.hasD hq).clm_apply (hv.hasD hq))]
  simp [add_comm]

theorem D_at (hA : P.Smooth A) (hq : q ∈ P.R) (v : F) (X : V) :
    P.D (fun q => A q v) q X = P.D A q X v := by
  rw [D_apply hA (.const v) hq,D_const]
  simp

theorem D_apply₂ (hB : P.Smooth B) (hv : P.Smooth v) (hw : P.Smooth w) (hq : q ∈ P.R) (X : V) :
    P.D (fun q => B q (v q) (w q)) q X =
      P.D B q X (v q) (w q) + B q (P.D v q X) (w q) + B q (v q) (P.D w q X) := by
  rw [D_apply (hB.apply hv) hw hq,D_apply hB hv hq]
  rfl

theorem D_map (L : F →L[ℝ] G) (hf : P.Smooth f) (hq : q ∈ P.R) :
    P.D (fun q => L (f q)) q = L.comp (P.D f q) :=
  D_eq_of hq (L.hasFDerivAt.comp_hasFDerivWithinAt q.1 (hf.hasD hq))

theorem D_sum {ι : Type*} {s : Finset ι} {φ : ι → V × Θ → F}
    (h : ∀ i ∈ s, P.Smooth (φ i)) (hq : q ∈ P.R) :
    P.D (fun q => ∑ i ∈ s, φ i q) q = ∑ i ∈ s, P.D (φ i) q :=
  D_eq_of hq (HasFDerivWithinAt.fun_sum fun i hi => (h i hi).hasD hq)

theorem D_inv (ha : P.Smooth a) (hq : q ∈ P.R) (h : a q ≠ 0) :
    P.D (fun q => (a q)⁻¹) q = -(a q ^ 2)⁻¹ • P.D a q :=
  D_eq_of hq ((hasDerivAt_inv h).comp_hasFDerivWithinAt q.1 (ha.hasD hq))

theorem D_log (ha : P.Smooth a) (hq : q ∈ P.R) (h : a q ≠ 0) :
    P.D (fun q => Real.log (a q)) q = (a q)⁻¹ • P.D a q :=
  D_eq_of hq ((ha.hasD hq).log h)

/-! ### Angular derivatives -/

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem dot_const (y : F) (q : V × Θ) : dot ϑ (fun _ : V × Θ => y) q = 0 := by
  simp [dot]

theorem dot_eq_of {y : F} (hf : P.Smooth f) (hq : q ∈ P.R)
    (h : HasDerivAt (fun r : ℝ => f (q.1,q.2+r•ϑ)) y 0) : dot ϑ f q = y :=
  (hf.hasDot ϑ hq).unique h

theorem dot_add (hf : P.Smooth f) (hf' : P.Smooth f') (hq : q ∈ P.R) :
    dot ϑ (fun q => f q + f' q) q = dot ϑ f q + dot ϑ f' q :=
  dot_eq_of ϑ (hf.add hf') hq ((hf.hasDot ϑ hq).add (hf'.hasDot ϑ hq))

theorem dot_sub (hf : P.Smooth f) (hf' : P.Smooth f') (hq : q ∈ P.R) :
    dot ϑ (fun q => f q - f' q) q = dot ϑ f q - dot ϑ f' q :=
  dot_eq_of ϑ (hf.sub hf') hq ((hf.hasDot ϑ hq).sub (hf'.hasDot ϑ hq))

theorem dot_neg (hf : P.Smooth f) (hq : q ∈ P.R) :
    dot ϑ (fun q => -f q) q = -dot ϑ f q :=
  dot_eq_of ϑ hf.neg hq (hf.hasDot ϑ hq).neg

theorem dot_smul (ha : P.Smooth a) (hf : P.Smooth f) (hq : q ∈ P.R) :
    dot ϑ (fun q => a q • f q) q = dot ϑ a q • f q + a q • dot ϑ f q := by
  have h := (ha.hasDot ϑ hq).smul (hf.hasDot ϑ hq)
  rw [dot_eq_of ϑ (ha.smul hf) hq h]
  simp [add_comm]

theorem dot_mul (ha : P.Smooth a) (hc : P.Smooth c) (hq : q ∈ P.R) :
    dot ϑ (fun q => a q * c q) q = dot ϑ a q * c q + a q * dot ϑ c q :=
  dot_smul ϑ ha hc hq

theorem dot_apply (hA : P.Smooth A) (hv : P.Smooth v) (hq : q ∈ P.R) :
    dot ϑ (fun q => A q (v q)) q = dot ϑ A q (v q) + A q (dot ϑ v q) := by
  rw [dot_eq_of ϑ (hA.apply hv) hq ((hA.hasDot ϑ hq).clm_apply (hv.hasDot ϑ hq))]
  simp

theorem dot_at (hA : P.Smooth A) (hq : q ∈ P.R) (v : F) :
    dot ϑ (fun q => A q v) q = dot ϑ A q v := by
  rw [dot_apply ϑ hA (.const v) hq,dot_const]
  simp

theorem dot_apply₂ (hB : P.Smooth B) (hv : P.Smooth v) (hw : P.Smooth w) (hq : q ∈ P.R) :
    dot ϑ (fun q => B q (v q) (w q)) q =
      dot ϑ B q (v q) (w q) + B q (dot ϑ v q) (w q) + B q (v q) (dot ϑ w q) := by
  rw [dot_apply ϑ (hB.apply hv) hw hq,dot_apply ϑ hB hv hq]
  rfl

theorem dot_map (L : F →L[ℝ] G) (hf : P.Smooth f) (hq : q ∈ P.R) :
    dot ϑ (fun q => L (f q)) q = L (dot ϑ f q) := by
  have h := dot_apply ϑ (.const L) hf hq
  rwa [dot_const,zero_apply,zero_add] at h

/-- A linear map of the fibre which does not depend on the angle. -/
theorem dot_fiber (C : V → F →L[ℝ] G) (hf : P.Smooth f) (hq : q ∈ P.R) :
    dot ϑ (fun q => C q.1 (f q)) q = C q.1 (dot ϑ f q) := by
  have hi : ContinuousOn (fun ξ : Θ => (q.1,ξ)) P.Ξ := by fun_prop
  have hd : DifferentiableAt ℝ (fun ξ => f (q.1,ξ)) q.2 :=
    ((hf.differentiableOn (by simp)).comp
      (((differentiableOn_const q.1).prodMk differentiableOn_id)) fun ξ hξ => ⟨hq.1,hξ⟩
      ).differentiableAt (P.openΞ.mem_nhds hq.2)
  have h := (C q.1).hasFDerivAt.comp q.2 hd.hasFDerivAt
  change fderiv ℝ ((C q.1) ∘ fun ξ => f (q.1,ξ)) q.2 ϑ = _
  rw [h.fderiv]
  rfl

theorem dot_sum {ι : Type*} {s : Finset ι} {φ : ι → V × Θ → F}
    (h : ∀ i ∈ s, P.Smooth (φ i)) (hq : q ∈ P.R) :
    dot ϑ (fun q => ∑ i ∈ s, φ i q) q = ∑ i ∈ s, dot ϑ (φ i) q :=
  dot_eq_of ϑ (Smooth.sum h) hq (HasDerivAt.fun_sum fun i hi => (h i hi).hasDot ϑ hq)

theorem dot_inv (ha : P.Smooth a) (hq : q ∈ P.R) (h : ∀ q ∈ P.R, a q ≠ 0) :
    dot ϑ (fun q => (a q)⁻¹) q = -(dot ϑ a q) / a q ^ 2 := by
  have h₀ : a (q.1,q.2+(0:ℝ)•ϑ) = a q := by simp
  have hd := (ha.hasDot ϑ hq).fun_inv (by rw [h₀]; exact h q hq)
  rw [h₀] at hd
  exact dot_eq_of ϑ (ha.inv h) hq hd

theorem dot_log (ha : P.Smooth a) (hq : q ∈ P.R) (h : ∀ q ∈ P.R, a q ≠ 0) :
    dot ϑ (fun q => Real.log (a q)) q = dot ϑ a q / a q := by
  have h₀ : a (q.1,q.2+(0:ℝ)•ϑ) = a q := by simp
  have hd := (ha.hasDot ϑ hq).log (by rw [h₀]; exact h q hq)
  rw [h₀] at hd
  exact dot_eq_of ϑ (ha.log h) hq hd

/-- The scalar product rule `d_ω(Xf) = (d_ωX)f + X(d_ωf)`. -/
theorem dot_along (hf : P.Smooth f) {X : V × Θ → V} (hX : P.Smooth X) (hq : q ∈ P.R) :
    dot ϑ (fun q => P.D f q (X q)) q = P.D f q (dot ϑ X q) + P.D (dot ϑ f) q (X q) := by
  rw [dot_apply ϑ hf.D hX hq,hf.dot_D ϑ hq,add_comm]

end
end Curvature.Optical.AngularGeometry.Patch
