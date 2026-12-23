import Curvature.ProductSlab.Norms
import Curvature.ProductSlab.Parts
import Curvature.Strichartz.Parametrix.Hypotheses

/-!
# Lengths of the derivative arrays of complex scalars

For `st:strichartz-energy-bridge:completed-wave:annular`. The Euclidean lengths of the arrays `dφ`,
`Tφ`, `d²φ`, `∇²φ`, `dTφ`, `□φ` and `d□φ` of a smooth complex scalar in an adapted frame are the
Hermitian lengths of the corresponding real arrays, and `|∂φ| ≤ |dφ| + |Tφ|` for the array of all
four frame derivatives.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strichartz.FixedFace

open Atoms (arraySq)
open Connection (D)
open ProductSlab (herm gradLen timeLen secondLen hessLen boxLen arraySq_nonneg)
open Restart.Completed.Annular (LocallyExtends smoothScalar_iff)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- Both real components of a complex scalar are smooth by local extension. -/
structure SmoothParts (I : ModelWithCorners ℝ E H) (φ : M → ℂ) : Prop where
  re : SmoothScalar I fun q => (φ q).re
  im : SmoothScalar I fun q => (φ q).im

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem smoothParts_of {φ : M → ℂ} (h : LocallyExtends I ∞ φ) : SmoothParts I φ := by
  have key (L : ℂ →L[ℝ] ℝ) : SmoothScalar I fun q => L (φ q) := by
    refine smoothScalar_iff.mpr fun p a hp => ?_
    obtain ⟨g,O,hO,hm,hg,he⟩ := h p a hp
    exact ⟨L ∘ g,O,hO,hm,L.contDiff.comp_contDiffOn hg,fun y hy => congrArg L (he hy)⟩
  exact ⟨key Complex.reCLM,key Complex.imCLM⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem smoothParts_iff {φ : M → ℂ} : SmoothParts I φ ↔ LocallyExtends I ∞ φ := by
  refine ⟨fun h p a hp => ?_,smoothParts_of⟩
  obtain ⟨g₁,O₁,o₁,m₁,s₁,e₁⟩ := smoothScalar_iff.mp h.re p a hp
  obtain ⟨g₂,O₂,o₂,m₂,s₂,e₂⟩ := smoothScalar_iff.mp h.im p a hp
  refine ⟨fun y => Complex.equivRealProdCLM.symm (g₁ y,g₂ y),O₁ ∩ O₂,o₁.inter o₂,⟨m₁,m₂⟩,
    Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
      ((s₁.mono inter_subset_left).prodMk (s₂.mono inter_subset_right)),fun y hy => ?_⟩
  exact Complex.ext (e₁ ⟨hy.1,hy.2.1⟩) (e₂ ⟨hy.1,hy.2.2⟩)

namespace SmoothParts

variable {φ : M → ℂ} (h : SmoothParts I φ) (C : Connection.Setting I g t) (p : M)
include h

omit [FiniteDimensional ℝ E] in
theorem mdifferentiable : MDifferentiableAt I 𝓘(ℝ,ℂ) φ p := by
  have h₁ : MDifferentiableAt I 𝓘(ℝ,ℝ × ℝ) (fun q => ((φ q).re,(φ q).im)) p :=
    (h.re.mdifferentiable p).prodMk_space (h.im.mdifferentiable p)
  have h₂ : MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℂ) Complex.equivRealProdCLM.symm
      ((φ p).re,(φ p).im) :=
    Complex.equivRealProdCLM.symm.differentiableAt.mdifferentiableAt
  exact MDifferentiableAt.comp (f := fun q => ((φ q).re,(φ q).im)) p h₂ h₁

/-- The frame derivatives act on the real components. -/
theorem parts (α : Fin 4) :
    (fun q => (partialD C φ α q).re) = D I (C.e α) (fun q => (φ q).re) ∧
      (fun q => (partialD C φ α q).im) = D I (C.e α) fun q => (φ q).im :=
  ⟨funext fun q => (partialD_parts C (h.mdifferentiable q) α).1,
    funext fun q => (partialD_parts C (h.mdifferentiable q) α).2⟩

theorem derivative (α : Fin 4) : SmoothParts I (partialD C φ α) where
  re := (h.parts C α).1 ▸ h.re.directional (C.smooth α)
  im := (h.parts C α).2 ▸ h.im.directional (C.smooth α)

theorem box : SmoothParts I (boxD C φ) :=
  ⟨Atoms.smooth_box C h.re,Atoms.smooth_box C h.im⟩

theorem partial_sq (α : Fin 4) : ‖partialD C φ α p‖ ^ 2 =
    D I (C.e α) (fun q => (φ q).re) p ^ 2 + D I (C.e α) (fun q => (φ q).im) p ^ 2 := by
  have e := partialD_parts C (h.mdifferentiable p) α
  rw [Complex.sq_norm,Complex.normSq_apply,← e.1,← e.2]
  ring

/-- `|dφ|` -/
theorem spatial_norm : ‖spatialD C φ p‖ = herm (gradLen C) φ p := by
  rw [array_norm]
  refine congrArg Real.sqrt ?_
  rw [gradLen,gradLen,Real.sq_sqrt (arraySq_nonneg _),Real.sq_sqrt (arraySq_nonneg _),arraySq,
    arraySq,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h.partial_sq C p i.succ

/-- `|Tφ|` -/
theorem time_norm : ‖partialD C φ 0 p‖ = herm (timeLen C) φ p := by
  rw [← Real.sqrt_sq (norm_nonneg (partialD C φ 0 p)),h.partial_sq C p 0]
  refine congrArg Real.sqrt ?_
  rw [timeLen,timeLen,sq_abs,sq_abs]
  rfl

/-- `|d²φ|` -/
theorem second_norm : ‖secondD C φ p‖ = herm (secondLen C) φ p := by
  have hs (f : M → ℝ) : 0 ≤ ∑ j, arraySq (C.d (fun q => C.d f q j) p) :=
    Finset.sum_nonneg fun _ _ => arraySq_nonneg _
  rw [array_norm]
  refine congrArg Real.sqrt ?_
  rw [secondLen,secondLen,Real.sq_sqrt (hs _),Real.sq_sqrt (hs _),Fintype.sum_prod_type_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [arraySq,arraySq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine ((h.derivative C j.succ).partial_sq C p i.succ).trans ?_
  rw [(h.parts C j.succ).1,(h.parts C j.succ).2]
  rfl

/-- `|∇²φ|` -/
theorem hessian_norm : ‖hessianD C φ p‖ = herm (hessLen C) φ p := by
  have hs (f : M → ℝ) : 0 ≤ ∑ i, ∑ j, C.spatialHessian f i j p ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e (i j : Fin 3) : (hessianD C φ p (i,j)).re =
        C.spatialHessian (fun q => (φ q).re) i j p ∧
      (hessianD C φ p (i,j)).im = C.spatialHessian (fun q => (φ q).im) i j p := by
    have k := h.parts C j.succ
    have k' := partialD_parts C ((h.derivative C j.succ).mdifferentiable p) i.succ
    rw [k.1,k.2] at k'
    have hl (l : Fin 3) := partialD_parts C (h.mdifferentiable p) l.succ
    constructor
    · change (partialD C (partialD C φ j.succ) i.succ p -
        ∑ l, Gamma C i j l p • partialD C φ l.succ p).re = _
      rw [Complex.sub_re,Complex.re_sum,k'.1]
      refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun l _ => ?_)
      rw [Complex.real_smul,Complex.re_ofReal_mul,(hl l).1]
      rfl
    · change (partialD C (partialD C φ j.succ) i.succ p -
        ∑ l, Gamma C i j l p • partialD C φ l.succ p).im = _
      rw [Complex.sub_im,Complex.im_sum,k'.2]
      refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun l _ => ?_)
      rw [Complex.real_smul,Complex.im_ofReal_mul,(hl l).2]
      rfl
  rw [array_norm]
  refine congrArg Real.sqrt ?_
  rw [hessLen,hessLen,Real.sq_sqrt (hs _),Real.sq_sqrt (hs _),Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm,Complex.normSq_apply,(e i j).1,(e i j).2]
  exact congrArg₂ (· + ·) (sq _).symm (sq _).symm

/-- `|dTφ|` -/
theorem spatial_time_norm : ‖spatialD C (partialD C φ 0) p‖ =
    herm (fun f => gradLen C (C.T f)) φ p := by
  refine ((h.derivative C 0).spatial_norm C p).trans ?_
  change √(gradLen C (fun q => (partialD C φ 0 q).re) p ^ 2 +
    gradLen C (fun q => (partialD C φ 0 q).im) p ^ 2) = _
  rw [(h.parts C 0).1,(h.parts C 0).2]
  rfl

omit h in
/-- `|□φ|` -/
theorem box_norm (φ : M → ℂ) : ‖boxD C φ p‖ = herm (boxLen C) φ p := by
  rw [Complex.norm_eq_sqrt_sq_add_sq,herm,boxLen,boxLen,sq_abs,sq_abs]
  rfl

/-- `|d□φ|` -/
theorem spatial_box_norm : ‖spatialD C (boxD C φ) p‖ =
    herm (fun f => gradLen C (C.box f)) φ p := (h.box C).spatial_norm C p

omit h in
/-- The array of the four frame derivatives has the length `(|dφ|² + |Tφ|²)^{1/2}`. -/
theorem full_sq (φ : M → ℂ) :
    ‖fullD C φ p‖ ^ 2 = ‖partialD C φ 0 p‖ ^ 2 + ‖spatialD C φ p‖ ^ 2 := by
  rw [array_norm,array_norm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Fin.sum_univ_succ]
  rfl

omit h in
theorem full_le (φ : M → ℂ) : ‖fullD C φ p‖ ≤ ‖spatialD C φ p‖ + ‖partialD C φ 0 p‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [full_sq,add_sq]
  nlinarith [mul_nonneg (norm_nonneg (spatialD C φ p)) (norm_nonneg (partialD C φ 0 p))]

end SmoothParts
end Curvature.Strichartz.FixedFace
