import Curvature.Optical.HessianProjection.CoefficientRows

/-!
# The common spatial vector of two phases

Lemma `st:fd143-1:nonaffinity-current`. For `W = N+N'` the derivative of `s` is
`W(s) = Θ(V,V)+Θ'(U,U)+(1+s)(α·V+α'·U)`, and on `{h>0}` one has
`Div₄(W/h) = (tr Θ+tr Θ'+W(log n))/h+2sW(s)/h²`. The proof uses `∇_WN = ΘV+(1+s)α`,
`∇_WN' = Θ'U+(1+s)α'`, the traces of `∇N` and `∇N'` and the derivative of `h⁻¹` along the slice.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open ClosedData (coords)
open Slab (side coord)
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

/-- `W = N+N'`. -/
def sumN (p : ℝ × M) (θ θ' : A) : E := PhaseSlab.normal P p θ + PhaseSlab.normal P p θ'

variable {p : ℝ × M} {θ θ' : A} (hθ : θ ∈ O) (hθ' : θ' ∈ O)
include hθ hθ'

section Slice

variable (hp : p.1 ∈ J.carrier)
include hp

/-- `∇_WN = ΘV+(1+s)α` and `∇_WN' = Θ'U+(1+s)α'`. -/
theorem sum_derivatives :
    nablaN P p θ (sumN P p θ θ') = endo D p (Theta P p θ) (V P p θ θ') +
      (1 + s P p θ θ') • alpha P p θ ∧
    nablaN P p θ' (sumN P p θ θ') = endo D p (Theta P p θ') (U P p θ θ') +
      (1 + s P p θ θ') • alpha P p θ' := by
  obtain ⟨-,c₂,c₃,-⟩ := angle_derivatives P hp hθ hθ'
  constructor
  · rw [sumN,map_add,c₃]
    change alpha P p θ + _ = _
    module
  · have h : sumN P p θ θ' = U P p θ θ' + (1 + s P p θ θ') • PhaseSlab.normal P p θ' := by
      rw [sumN,U]
      module
    rw [h,map_add,map_smul,c₂]
    rfl

/-- **Lemma** `st:fd143-1:nonaffinity-current`, the derivative of `s` along `W`. -/
theorem sum_slope : diff J (fun q => s P q θ θ') p ((0:ℝ),sumN P p θ θ') =
    Theta P p θ (V P p θ θ') (V P p θ θ') + Theta P p θ' (U P p θ θ') (U P p θ θ') +
      (1 + s P p θ θ') * (D.slice p (alpha P p θ) (V P p θ θ') +
        D.slice p (alpha P p θ') (U P p θ θ')) := by
  obtain ⟨c₁,c₂⟩ := sum_derivatives P hθ hθ' hp
  obtain ⟨d₁,d₂⟩ := nablaN_other P hp hθ hθ' (sumN P p θ θ')
  refine (s_derivative P hp hθ hθ' _).trans ?_
  rw [d₁,d₂,c₁,c₂,map_add,map_add,map_smul,map_smul,add_apply,add_apply,smul_apply,smul_apply,
    endo_pair hp,endo_pair hp,smul_eq_mul,smul_eq_mul]
  ring

omit hθ' in
/-- `Div₄N = tr Θ+N(log n)`. -/
theorem div4_normal : div4 D (fun q => PhaseSlab.normal P q θ) p =
    formTrace D p (Theta P p θ) +
      diff J (fun q => Real.log (D.n q)) p ((0:ℝ),PhaseSlab.normal P p θ) := by
  rw [div4_log (D := D) hp,sliceDiv_trace hp (smooth_normal P hθ)]
  exact congrArg (· + _) (trace_nablaN P hp hθ)

/-- `Div₄W = tr Θ+tr Θ'+W(log n)`. -/
theorem div4_sum : div4 D (fun q => sumN P q θ θ') p = formTrace D p (Theta P p θ) +
    formTrace D p (Theta P p θ') +
      diff J (fun q => Real.log (D.n q)) p ((0:ℝ),sumN P p θ θ') := by
  have h := div4_add (D := D) hp (slice_diff (smooth_normal P hθ) hp)
    (slice_diff (smooth_normal P hθ') hp)
  rw [div4_normal P hθ hp,div4_normal P hθ' hp] at h
  refine h.trans ?_
  have h₁ : ((0:ℝ),sumN P p θ θ') =
      ((0:ℝ),PhaseSlab.normal P p θ) + ((0:ℝ),PhaseSlab.normal P p θ') :=
    Prod.ext (add_zero _).symm rfl
  rw [h₁,map_add]
  ring

end Slice

/-- The derivative of `h⁻¹` along the slice is `2sY(s)/h²`. -/
theorem inverse_slope (h₀ : p ∈ domain P θ θ') (Y : E) :
    diff J (fun r => (sinSq P r θ θ')⁻¹) p ((0:ℝ),Y) =
      2 * s P p θ θ' * diff J (fun q => s P q θ θ') p ((0:ℝ),Y) / sinSq P p θ θ' ^ 2 := by
  have hs := (regular_of_smooth (smooth_s P hθ hθ') 1 (space J M)).hasDiff relOpen_space h₀.1 le_rfl
  have hx : p.2 ∈ (preferred (E := E) p).source := preferred_source p
  have e : coord (preferred (E := E) p) (fun r => s P r θ θ') (coords (preferred p) p) =
      s P p θ θ' := coord_apply hx _
  have h₁ : HasDerivAt (fun x : ℝ => (1-x^2)⁻¹)
      (2 * s P p θ θ' / sinSq P p θ θ' ^ 2) (s P p θ θ') := by
    have h := ((hasDerivAt_pow 2 (s P p θ θ')).const_sub 1).inv h₀.2.ne'
    refine h.congr_deriv ?_
    rw [← sinSq]
    ring
  have h₂ := h₁.comp_hasFDerivWithinAt_of_eq _ hs e.symm
  rw [diff_of_has (f := fun r => (sinSq P r θ θ')⁻¹) h₀.1.1 h₂,smul_apply,smul_eq_mul]
  ring

/-- **Lemma** `st:fd143-1:nonaffinity-current`, on the set `{h>0}`. -/
theorem nonaffinity_current (h₀ : p ∈ domain P θ θ') :
    diff J (fun q => s P q θ θ') p ((0:ℝ),sumN P p θ θ') =
      Theta P p θ (V P p θ θ') (V P p θ θ') + Theta P p θ' (U P p θ θ') (U P p θ θ') +
        (1 + s P p θ θ') * (D.slice p (alpha P p θ) (V P p θ θ') +
          D.slice p (alpha P p θ') (U P p θ θ')) ∧
    div4 D (fun q => (sinSq P q θ θ')⁻¹ • sumN P q θ θ') p =
      (formTrace D p (Theta P p θ) + formTrace D p (Theta P p θ') +
        diff J (fun q => Real.log (D.n q)) p ((0:ℝ),sumN P p θ θ')) / sinSq P p θ θ' +
      2 * s P p θ θ' * diff J (fun q => s P q θ θ') p ((0:ℝ),sumN P p θ θ') /
        sinSq P p θ θ' ^ 2 := by
  refine ⟨sum_slope P hθ hθ' h₀.1.1,?_⟩
  have hr := regular_inverse (m := 1) P hθ hθ' (subset_refl (domain P θ θ'))
  have hW : SliceDiff (fun q => sumN P q θ θ') p :=
    mdifferentiableAt_add_section (E := fun x : M => TangentSpace 𝓘(ℝ,E) x)
      (slice_diff (smooth_normal P hθ) h₀.1.1) (slice_diff (smooth_normal P hθ') h₀.1.1)
  have hΩ : RelOpen J (domain P θ θ') := domain_open P hθ hθ'
  rw [div4_smul (D := D) h₀.1.1 hW (f := fun r => (sinSq P r θ θ')⁻¹)
    (hr.slice hΩ h₀ le_rfl).mdifferentiableAt,hr.slice_derivative hΩ h₀ le_rfl,
    inverse_slope P hθ hθ' h₀,div4_sum P hθ hθ' h₀.1.1]
  ring

end Curvature.Optical.Canonical
