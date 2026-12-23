import Curvature.Measure.CoordinateDensity.Differential
import Curvature.Optical.ShortNull.Slab.Length
import Curvature.Optical.ShortNull.Sobolev.StripSections

/-!
# First derivatives of a function on a short null slab

The derivatives in Lemma `st:short-null:chart`. A function on the slab is `C¹` when it is `C¹` in
the global chart up to both caps. Its derivative is then defined on the vectors tangent to the
slab. The generator gives `Lf`, and the square sum over an orthonormal basis of the section gives
`|∇̸f|`. For a function that is differentiable on the spacetime these are the ambient derivatives.
-/

open Filter Set Manifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull.Slab
open Heat.Plane (X)
open CoordinateDensity (covectorSq)
open Sobolev (axis classicalGradient)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {t₀ t₁ C : ℝ} (S : Slab I g t t₀ t₁ C) {𝕜 : Type*} [RCLike 𝕜] {z : ℝ × X} {p : M}
    {f : M → 𝕜}

local notation "D" => Strip t₀ t₁

/-- The coordinates of a point of the slab in its global chart. -/
def coord (p : M) : ℝ × X := Function.invFunOn S.Ψ D p

theorem coord_map (hz : z ∈ D) : S.coord (S.Ψ z) = z := S.injOn.leftInvOn_invFunOn hz

/-- `f ∈ C¹(𝓗)`, with one-sided derivatives at the two caps. -/
def Regular (f : M → 𝕜) : Prop := ContDiffOn ℝ 1 (f ∘ S.Ψ) D

/-- The derivative of a function on the slab in the direction of a tangent vector of the slab. -/
def tangential (f : M → 𝕜) (p : M) (w : TangentSpace I p) : 𝕜 :=
  fderivWithin ℝ (f ∘ S.Ψ) D (S.coord p)
    (Function.invFun (fun v => (S.push (S.coord p) v : E)) (w : E))

theorem tangential_push (hz : z ∈ D) (f : M → 𝕜) (v : ℝ × X) :
    S.tangential f (S.Ψ z) (S.push z v) = fderivWithin ℝ (f ∘ S.Ψ) D z v := by
  have h (w : ℝ × X) (hw : w = z) : fderivWithin ℝ (f ∘ S.Ψ) D w (Function.invFun
      (fun v => (S.push w v : E)) (S.push z v : E)) = fderivWithin ℝ (f ∘ S.Ψ) D z v := by
    subst hw
    exact congrArg _ (Function.leftInverse_invFun (S.immersion hz) v)
  exact h _ (S.coord_map hz)

theorem tangential_lift (hz : z ∈ D) (f : M → 𝕜) (v : X) :
    S.tangential f (S.Ψ z) (S.lift z v) = fderivWithin ℝ (f ∘ S.Ψ) D z ((0,v) : ℝ × X) :=
  S.tangential_push hz f (0,v)

/-- For a function on the spacetime this is the ambient differential on tangent vectors. -/
theorem tangential_ambient (hp : p ∈ S.carrier) (hf : MDifferentiableAt I 𝓘(ℝ,𝕜) f p)
    {w : TangentSpace I p} (hw : g p (S.L p) w = 0) : S.tangential f p w = mvfderiv I f p w := by
  obtain ⟨z,hz,rfl⟩ := S.exists_chart hp
  obtain ⟨v,rfl⟩ : w ∈ LinearMap.range (S.push z).toLinearMap := (S.tangent hz).ge hw
  have h := mfderiv_comp_mfderivWithin z hf ((S.smooth z hz).mdifferentiableWithinAt (by simp))
    (S.unique z hz).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at h
  exact (S.tangential_push hz f v).trans (DFunLike.congr_fun h v)

theorem regular_ambient (hf : ∀ p ∈ S.carrier, ContMDiffAt I 𝓘(ℝ,𝕜) 1 f p) : S.Regular f :=
  fun z hz => contMDiffWithinAt_iff_contDiffWithinAt.mp ((hf _ (S.mem hz)).comp_contMDiffWithinAt z
    ((S.smooth z hz).of_le (by simp)))

/-- The derivative `Lf` along the generator. -/
def nullRate (f : M → 𝕜) (p : M) : 𝕜 := S.tangential f p (S.L p)

/-- The time derivative in the chart is `nLf`. -/
theorem time_rate (hz : z ∈ D) (f : M → 𝕜) :
    fderivWithin ℝ (f ∘ S.Ψ) D z ((1,0) : ℝ × X) =
      lapse I g t (S.Ψ z) • S.nullRate f (S.Ψ z) := by
  have hn := (S.lapse_pos (S.Ψ z)).ne'
  have hL : S.L (S.Ψ z) = S.push z ((lapse I g t (S.Ψ z))⁻¹ • ((1,0) : ℝ × X)) := by
    rw [map_smul,S.push_axis hz,smul_smul,inv_mul_cancel₀ hn,one_smul]
  rw [nullRate,hL,S.tangential_push hz,map_smul,smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem nullRate_ambient (hp : p ∈ S.carrier) (hf : MDifferentiableAt I 𝓘(ℝ,𝕜) f p) :
    S.nullRate f p = mvfderiv I f p (S.L p) :=
  S.tangential_ambient hp hf (S.null hp)

/-- The length `|∇̸f|` of the derivative along the sections, for the induced metric. -/
def sectionRate (f : M → 𝕜) (p : M) : ℝ :=
  √(∑ i, ‖S.tangential f p ((S.ambient.exists_basis p (S.sectionSpace p)).choose i :
    TangentSpace I p)‖ ^ 2)

theorem γ_invertible (hz : z ∈ D) : (S.γ z).IsInvertible := by
  have h := (S.chart hz.1).plane.riemannian.toSmoothMetric.invertible z.2
  change ((S.chart hz.1).plane.g z.2).IsInvertible at h
  rwa [S.chart_metric hz.1] at h

/-- The square sum over an orthonormal basis of the section is the length of the spatial derivative
for the inverse of the chart metric. -/
theorem section_square (hz : z ∈ D) (f : M → 𝕜) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {b : Basis κ ℝ (S.sectionSpace (S.Ψ z))}
    (hb : ∀ i j, S.ambient.flatOn _ _ (b i) (b j) = if i = j then 1 else 0) :
    ∑ i, ‖S.tangential f (S.Ψ z) (b i : TangentSpace I (S.Ψ z))‖ ^ 2 =
      covectorSq (S.γ z) ((fderivWithin ℝ (f ∘ S.Ψ) D z).comp (ContinuousLinearMap.inr ℝ ℝ X)) := by
  have hi : Function.Injective (S.lift z).toLinearMap := fun u v h =>
    (Prod.ext_iff.mp (S.immersion hz (a₁ := (0,u)) (a₂ := (0,v)) h)).2
  let e : X ≃ₗ[ℝ] S.sectionSpace (S.Ψ z) :=
    (LinearEquiv.ofInjective _ hi).trans (LinearEquiv.ofEq _ _ (S.sectionSpace_eq hz).symm)
  have he (v : X) : (e v : TangentSpace I (S.Ψ z)) = S.lift z v := rfl
  let b' : Basis κ ℝ X := b.map e.symm
  have hv (i : κ) : S.lift z (b' i) = (b i : TangentSpace I (S.Ψ z)) := by
    rw [← he,Basis.map_apply,LinearEquiv.apply_symm_apply]
  have ho : Observer.OrthoFrame (S.γ z).toBilinForm b' := fun i j => by
    change S.γ z (b' i) (b' j) = _
    rw [← hb i j,S.section_metric,S.γ_apply,hv,hv]
  rw [CoordinateDensity.covectorSq_frame (S.γ_invertible hz) ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hv,S.tangential_lift hz]
  rfl

theorem sectionRate_chart (hz : z ∈ D) (f : M → 𝕜) : S.sectionRate f (S.Ψ z) =
    √(covectorSq (S.γ z) ((fderivWithin ℝ (f ∘ S.Ψ) D z).comp
      (ContinuousLinearMap.inr ℝ ℝ X))) :=
  congrArg Real.sqrt (S.section_square hz f (S.ambient.exists_basis _ _).choose_spec)

/-- Every orthonormal basis of the section gives the same length. -/
theorem sectionRate_frame (hp : p ∈ S.carrier) (f : M → 𝕜) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {b : Basis κ ℝ (S.sectionSpace p)}
    (hb : ∀ i j, S.ambient.flatOn _ _ (b i) (b j) = if i = j then 1 else 0) :
    S.sectionRate f p = √(∑ i, ‖S.tangential f p (b i : TangentSpace I p)‖ ^ 2) := by
  obtain ⟨z,hz,rfl⟩ := S.exists_chart hp
  rw [S.section_square hz f hb,S.sectionRate_chart hz]

/-- The spatial gradient in the chart and the section gradient bound each other. -/
theorem section_bounds (hf : S.Regular f) (hz : z ∈ D) :
    ‖classicalGradient (fun y => f (S.Ψ (z.1,y))) z.2‖ ^ 2 ≤ C * S.sectionRate f (S.Ψ z) ^ 2 ∧
      S.sectionRate f (S.Ψ z) ^ 2 ≤
        C * ‖classicalGradient (fun y => f (S.Ψ (z.1,y))) z.2‖ ^ 2 := by
  let P := (S.chart hz.1).plane
  let α := (fderivWithin ℝ (f ∘ S.Ψ) D z).comp (ContinuousLinearMap.inr ℝ ℝ X)
  have h := CoordinateDensity.covector_bounds P.riemannian P.one_le P.bounds z.2 α
  have hg : CoordinateDensity.form P.field z.2 = S.γ z := S.chart_metric hz.1 z.2
  have hd : HasFDerivAt (fun y => f (S.Ψ (z.1,y))) α z.2 :=
    strip_spatial (hf.differentiableOn one_ne_zero) hz
  have hn : ‖classicalGradient (fun y => f (S.Ψ (z.1,y))) z.2‖ ^ 2 = ∑ i, ‖α (axis i)‖ ^ 2 := by
    refine (Sobolev.gradient_norm_sq _).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (fun L : X →L[ℝ] 𝕜 => ‖L (axis i)‖ ^ 2) hd.fderiv
  rw [hg,← hn] at h
  have h₀ : 0 ≤ covectorSq (S.γ z) α :=
    le_trans (mul_nonneg (inv_nonneg.mpr P.pos.le) (sq_nonneg _)) h.1
  rw [S.sectionRate_chart hz,Real.sq_sqrt h₀]
  exact ⟨(inv_mul_le_iff₀ P.pos).mp h.1,h.2⟩

end Curvature.Optical.ShortNull.Slab
