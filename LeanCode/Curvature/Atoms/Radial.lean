import Curvature.Atoms.Radial.Polar

/-!
# Weighted radial transform and conjugation

Lemma 109.4 (`st:fm161-2:radial`). Pass from product classes to
Bochner classes only through `ProductL2.equiv`. The two section
isometries use the same Borel line measure. Reflection acts on the
line variable and leaves the angle unchanged.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real ComplexConjugate
noncomputable section

namespace Curvature.Atoms.Radial
open Angular (Space Sphere σ)
open Fourier ProductL2

local instance lineSeparable : SeparableSpace (Lp ℝ 2 (volume : Measure ℝ)) :=
  (separable_square_classes volume ℝ).1

abbrev Slices : Type := Lp Line 2 σ

def J : Output ≃ₗᵢ[ℂ] Slices := ProductL2.equiv ℂ σ volume

theorem section_rep (g : Output) :
    ∀ᵐ w ∂σ, (fun v => g (w,v)) =ᵐ[volume] J g w := represents g

def transform : W →L[ℂ] Output :=
  J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((FourierScale.positive.compLpL 2 σ).comp
      (J.toContinuousLinearEquiv.toContinuousLinearMap.comp polar.toContinuousLinearMap))

theorem transform_slices (g : W) :
    J (transform g) = FourierScale.positive.compLpL 2 σ (J (polar g)) :=
  J.apply_symm_apply _

theorem transform_ae (g : W) :
    ∀ᵐ w ∂σ, J (transform g) w = FourierScale.positive (J (polar g) w) := by
  rw [transform_slices]
  exact FourierScale.positive.coeFn_compLpL _

/-- Almost every line has the specified transform, with the original
Borel representative at positive radii. -/
theorem slices {g : W} {f : Space → ℂ} (hf : Measurable f) (he : g.rep =ᵐ[volume] f) :
    ∀ᵐ w ∂σ, MemLp (fun r => raw f (w,r)) 2 volume ∧
      J (transform g) w = FourierScale.positive (slice volume (raw f) w) ∧
      (fun v => transform g (w,v)) =ᵐ[volume] FourierScale.positive (slice volume (raw f) w) := by
  have ha := Measure.ae_ae_eq_curry_of_prod (polar_rep hf he)
  filter_upwards [ha,section_rep (polar g),transform_ae g,section_rep (transform g)]
    with w hw hp ht hv
  have h : (fun r => raw f (w,r)) =ᵐ[volume] J (polar g) w := hw.symm.trans hp
  have hh : slice volume (raw f) w = J (polar g) w := slice_of_ae h
  rw [hh]
  exact ⟨(Lp.memLp _).ae_eq h.symm,ht,hv.trans (.of_eq (congrArg (fun h : Line => (h : ℝ → ℂ)) ht))⟩

private theorem scale (u : Slices) :
    ‖FourierScale.positive.compLpL 2 σ u‖ = √(2 * π) * ‖u‖ := by
  have h : ‖FourierScale.positive.compLpL 2 σ u‖ = ‖√(2 * π) • u‖ := by
    rw [Lp.norm_def,Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae
    filter_upwards [FourierScale.positive.coeFn_compLpL u,Lp.coeFn_smul (√(2 * π)) u]
      with w hw hs
    rw [hw,hs,Pi.smul_apply,FourierScale.norm,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [h,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_transform (g : W) : ‖transform g‖ = √(2 * π) * ‖g‖ := by
  rw [← J.norm_map,transform_slices,scale,J.norm_map,polar.norm_map]

theorem reflection_preserving :
    MeasurePreserving (fun z : Sphere × ℝ => (z.1,-z.2)) product product :=
  (MeasurePreserving.id σ).prod Transport.reflection

def reflect : Output →ₗᵢ[ℂ] Output :=
  Lp.compMeasurePreservingₗᵢ ℂ _ reflection_preserving

theorem reflect_rep (g : Output) : ⇑(reflect g) =ᵐ[product] fun z => g (z.1,-z.2) :=
  Lp.coeFn_compMeasurePreserving g reflection_preserving

theorem reflect_slices (g : Output) :
    ∀ᵐ w ∂σ, J (reflect g) w = FourierScale.reflect (J g w) := by
  filter_upwards [Measure.ae_ae_eq_curry_of_prod (reflect_rep g),
    section_rep (reflect g),section_rep g] with w he h₁ h₂
  apply Lp.ext
  exact h₁.symm.trans (he.trans ((Transport.reflection.quasiMeasurePreserving.ae_eq_comp h₂).trans
    (FourierScale.reflect_rep _).symm))

theorem star_slices (g : Output) : ∀ᵐ w ∂σ, J (star g) w = star (J g w) := by
  filter_upwards [Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_star g),
    section_rep (star g),section_rep g] with w he h₁ h₂
  apply Lp.ext
  refine h₁.symm.trans (he.trans (EventuallyEq.trans ?_ (Lp.coeFn_star _).symm))
  exact h₂.mono fun _ hv => congrArg star hv

/-- Conjugation after reflection is equality of product L² classes. -/
theorem conjugate (g : W) : reflect (transform (star g)) = star (transform g) := by
  apply J.injective
  apply Lp.ext
  filter_upwards [reflect_slices (transform (star g)),star_slices (transform g),
    transform_ae (star g), transform_ae g,star_slices (polar g)] with w hr hs h₁ h₂ hp
  rw [hr,hs,h₁,h₂,polar_star,hp,FourierScale.conjugate]

theorem conjugate_ae (g : W) :
    ∀ᵐ z ∂product, transform (star g) (z.1,-z.2) = conj (transform g z) := by
  have h := reflect_rep (transform (star g))
  rw [conjugate] at h
  exact h.symm.trans (Lp.coeFn_star _)

/-- Jointly Borel representative of a parameterized family. There is
no integrability requirement in the parameter. -/
theorem joint {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ} {f : Γ → W}
    (hf : AEStronglyMeasurable f ν) :
    ∃ h : Γ × (Sphere × ℝ) → ℂ, Measurable h ∧ ∀ᵐ γ ∂ν,
      MemLp (fun z => h (γ,z)) 2 product ∧ slice product h γ = transform (f γ) := by
  letI : SeparableSpace (Lp ℝ 2 product) := Background.angle_line.2.2.2.2.2
  exact joint_measurable (transform.continuous.comp_aestronglyMeasurable hf)

end Curvature.Atoms.Radial
