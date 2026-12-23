import Curvature.Optical.HessianProjection.CoefficientDerivatives
import Curvature.Optical.HessianProjection.PhaseOperator

/-!
# Exact coefficient rows

Lemma `st:a17-b2-geometry:rows`. On `Ω₀` put `H = τ/q-Z/q²`, `J_Ξ = 2z/q`, `F = H+J_Ξ+K`. For
functions `f, f'` which are `C¹` near the point, `λλ'𝓑_U(iaFff'/λ') = Div₄(Fff'U/h)`, and the
product rule with `Uh = -2sσ`, `D_U = Div₄(U/h)` and the derivatives of the coefficients gives the
stated rows.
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
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

section Definitions

variable (p : ℝ × M) (θ θ' : A)

/-- `H = τ/q-Z/q²`. -/
def coefH : ℝ := tau P p θ / q P p θ θ' - Z P p θ θ' / q P p θ θ' ^ 2

/-- `J_Ξ = 2z/q`. -/
def coefJ : ℝ := 2 * z P p θ θ' / q P p θ θ'

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- `F = H+J_Ξ+K`. -/
theorem F_split : F P p θ θ' = coefH P p θ θ' + coefJ P p θ θ' + K P p θ' := rfl

/-- `D_U = Div₄(U/h)`. -/
def divU : ℝ := div4 D (fun r => (sinSq P r θ θ')⁻¹ • U P r θ θ') p

end Definitions

variable [IsManifold 𝓘(ℝ,G) ∞ A] {θ θ' : A} {l l' : ℝ} {Ω : Set (ℝ × M)} {m : ℕ} {p : ℝ × M}
    (hθ : θ ∈ O) (hθ' : θ' ∈ O)
include hθ hθ'

/-- `U(h⁻¹) = 2sσ/h²`. -/
theorem inverse_derivative (h₀ : p ∈ domain P θ θ') :
    diff J (fun r => (sinSq P r θ θ')⁻¹) p ((0:ℝ),U P p θ θ') =
      2 * s P p θ θ' * sigma P p θ θ' / sinSq P p θ θ' ^ 2 := by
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
  rw [diff_of_has (f := fun r => (sinSq P r θ θ')⁻¹) h₀.1.1 h₂,smul_apply,smul_eq_mul,sigma]
  ring

variable (hs : Ω ⊆ domain P θ θ')
include hs

theorem regular_inverse : RegularOn E J m (fun r => (sinSq P r θ θ')⁻¹) Ω :=
  (regular_of_smooth (smooth_sinSq P hθ hθ') m Ω).inv fun _ hr => (hs hr).2.ne'

/-- The canonical coefficient is smooth where `h > 0`. -/
theorem regular_F : RegularOn E J m (fun r => F P r θ θ') Ω := by
  have hq : RegularOn E J m (fun r => (q P r θ θ')⁻¹) Ω :=
    RegularOn.inv (fun χ hχ => ((regular_of_smooth (smooth_s P hθ hθ') m Ω) χ hχ).sub
      contDiffOn_const) fun r hr => (domain_range P (hs hr).2).2.2
  have hd {f : ℝ × M → ℝ} (hf : SmoothFunction J E f) := regular_of_smooth hf m Ω
  refine ((((hq.smul (hd (smooth_tau P hθ))).add ((hq.smul hq).smul
    ((hd (smooth_Z P hθ hθ')).comp_linear (-ContinuousLinearMap.id ℝ ℝ)))).add
      (hq.smul ((hd (smooth_z P hθ hθ')).comp_linear ((2:ℝ) • ContinuousLinearMap.id ℝ ℝ)))).add
        (hd (smooth_K P hθ'))).congr fun r _ => ?_
  change F P r θ θ' = (q P r θ θ')⁻¹ * tau P r θ + (q P r θ θ')⁻¹ * (q P r θ θ')⁻¹ *
    -Z P r θ θ' + (q P r θ θ')⁻¹ * (2 * z P r θ θ') + K P r θ'
  rw [F,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,sq,mul_inv]
  ring

variable (hΩ : RelOpen J Ω) (hp : p ∈ Ω)
include hΩ hp

/-- `D_U = (div_ΣU+𝔞·U)/h+2sσ/h²`. -/
theorem divU_eq : divU P p θ θ' = (sliceDiv D (fun r => U P r θ θ') p +
    D.slice p (logGrad D p) (U P p θ θ')) / sinSq P p θ θ' +
      2 * s P p θ θ' * sigma P p θ θ' / sinSq P p θ θ' ^ 2 := by
  have ht : p.1 ∈ J.carrier := hΩ.time hp
  have hr := regular_inverse (m := 1) P hθ hθ' hs
  have h := div4_smul (D := D) ht (slice_diff (smooth_U P hθ hθ') ht)
    (f := fun r => (sinSq P r θ θ')⁻¹) (hr.slice hΩ hp le_rfl).mdifferentiableAt
  rw [divU,h,hr.slice_derivative hΩ hp le_rfl,inverse_derivative P hθ hθ' (hs hp),div4]
  ring

variable {f g : ℝ × M → ℝ} (hf : RegularOn E J 1 f Ω) (hg : RegularOn E J 1 g Ω)
include hf hg

/-- The derivative of `Fff'/h` along `U`. -/
private theorem product_derivative :
    diff J (fun r => (sinSq P r θ θ')⁻¹ • (F P r θ θ' • (f r • g r))) p ((0:ℝ),U P p θ θ') =
      (sinSq P p θ θ')⁻¹ * (F P p θ θ' * (f p * diff J g p ((0:ℝ),U P p θ θ') +
        diff J f p ((0:ℝ),U P p θ θ') * g p) +
          diff J (fun r => F P r θ θ') p ((0:ℝ),U P p θ θ') * (f p * g p)) +
        2 * s P p θ θ' * sigma P p θ θ' / sinSq P p θ θ' ^ 2 * (F P p θ θ' * (f p * g p)) := by
  have hF := regular_F (m := 1) P hθ hθ' hs
  have hr := regular_inverse (m := 1) P hθ hθ' hs
  rw [hr.diff_smul hΩ hp (hF.smul (hf.smul hg)) le_rfl,hF.diff_smul hΩ hp (hf.smul hg) le_rfl,
    hf.diff_smul hΩ hp hg le_rfl,inverse_derivative P hθ hθ' (hs hp)]
  rfl

/-- `λλ'𝓑_U(iaFff'/λ') = Div₄(Fff'U/h)`, expanded by the product rule. -/
private theorem operator_eq (hl : l ≠ 0) (hl' : l' ≠ 0) :
    (l * l' : ℂ) * phaseOperator P θ θ' l (fun r => amplitude P r θ θ' l' f g) p =
      ((diff J (fun r => (sinSq P r θ θ')⁻¹ • (F P r θ θ' • (f r • g r))) p ((0:ℝ),U P p θ θ') +
        (sinSq P p θ θ')⁻¹ * div4 D (fun r => U P r θ θ') p *
          (F P p θ θ' * (f p * g p)) : ℝ) : ℂ) := by
  have ht : p.1 ∈ J.carrier := hΩ.time hp
  have hF := regular_F (m := 1) P hθ hθ' hs
  have hr := regular_inverse (m := 1) P hθ hθ' hs
  have hR := hF.smul (hf.smul hg)
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ (Complex.I / l')).comp Complex.ofRealCLM
  have hL (x : ℝ) : L x = Complex.I / l' * x := rfl
  have hw (r : ℝ × M) (h : r ∈ Ω) : phaseWeight P θ θ' r • amplitude P r θ θ' l' f g =
      L ((sinSq P r θ θ')⁻¹ • (F P r θ θ' • (f r • g r))) := by
    have hb : (P.b r θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (P.b_pos (hΩ.time h) hθ).ne'
    rw [hL,phaseWeight,amplitude,a,Complex.real_smul]
    simp only [smul_eq_mul]
    push_cast
    field_simp
  have hA : RegularOn E J 1 (fun r => amplitude P r θ θ' l' f g) Ω := by
    have ha : RegularOn E J 1 (fun r => (P.b r θ)⁻¹) Ω :=
      (regular_of_smooth (smooth_b P hθ) 1 Ω).inv fun r h => (P.b_pos (hΩ.time h) hθ).ne'
    refine ((ha.smul hR).comp_linear L).congr fun r _ => ?_
    rw [hL,amplitude,a]
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [phaseOperator_eq P hθ hθ' hΩ hs hA le_rfl hp,hΩ.diff_congr hp hw,
    (hr.smul hR).diff_linear hΩ hp le_rfl L,ContinuousLinearMap.comp_apply,hL]
  have h₁ := hw p hp
  rw [Complex.real_smul,hL] at h₁
  have hc : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  have hc' : (l' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl'
  have h₂ : ((phaseWeight P θ θ' p * div4 D (fun r => U P r θ θ') p : ℝ) : ℂ) *
      amplitude P p θ θ' l' f g = div4 D (fun r => U P r θ θ') p *
        (Complex.I / l' * ((sinSq P p θ θ')⁻¹ • (F P p θ θ' • (f p • g p)) : ℝ)) := by
    rw [← h₁]
    push_cast
    ring
  rw [h₂]
  simp only [smul_eq_mul]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- **Lemma** `st:a17-b2-geometry:rows`. The coefficient `𝔠 = 𝓑_U(iaFff'/λ')` where `h > 0`. The
functions `f, f'` are `C¹` near the point, up to the included time faces. -/
theorem coefficient_rows (hl : l ≠ 0) (hl' : l' ≠ 0) :
    (l * l' : ℂ) * phaseOperator P θ θ' l (fun r => amplitude P r θ θ' l' f g) p =
      ((F P p θ θ' * diff J f p ((0:ℝ),PhaseSlab.normal P p θ) * g p -
        s P p θ θ' * F P p θ θ' / sinSq P p θ θ' * diff J f p ((0:ℝ),V P p θ θ') * g p +
        F P p θ θ' / sinSq P p θ θ' * f p * diff J g p ((0:ℝ),U P p θ θ') +
        f p * g p * (diff J (fun r => tau P r θ) p ((0:ℝ),PhaseSlab.normal P p θ) / q P p θ θ' -
          s P p θ θ' * diff J (fun r => tau P r θ) p ((0:ℝ),V P p θ θ') /
            (sinSq P p θ θ' * q P p θ θ') -
          sliceD D p (fun r => two (chi P r θ')) (U P p θ θ') (fun _ => U P p θ θ') /
            (sinSq P p θ θ' * q P p θ θ' ^ 2) +
          2 * sliceD D p (fun r => one (Xi P r θ')) (U P p θ θ') (fun _ => U P p θ θ') /
            (sinSq P p θ θ' * q P p θ θ') +
          screenD P p θ' (fun r => K P r θ') (U P p θ θ') / sinSq P p θ θ' -
          tau P p θ * sigma P p θ θ' / (sinSq P p θ θ' * q P p θ θ' ^ 2) +
          2 * Z P p θ θ' * sigma P p θ θ' / (sinSq P p θ θ' * q P p θ θ' ^ 3) -
          2 * chi P p θ' (acceleration P p θ θ') (U P p θ θ') /
            (sinSq P p θ θ' * q P p θ θ' ^ 2) -
          2 * z P p θ θ' * sigma P p θ θ' / (sinSq P p θ θ' * q P p θ θ' ^ 2) +
          2 * Xi P p θ' (acceleration P p θ θ') / (sinSq P p θ θ' * q P p θ θ') +
          tau P p θ * divU P p θ θ' / q P p θ θ' -
          Z P p θ θ' * divU P p θ θ' / q P p θ θ' ^ 2 +
          2 * z P p θ θ' * divU P p θ θ' / q P p θ θ' + K P p θ' * divU P p θ θ') : ℝ) : ℂ) := by
  have ht : p.1 ∈ J.carrier := hΩ.time hp
  have h₀ : sinSq P p θ θ' ≠ 0 := (hs hp).2.ne'
  have h₁ : q P p θ θ' ≠ 0 := (domain_range P (hs hp).2).2.2
  obtain ⟨c₁,c₂,c₃,c₄,c₅⟩ := coefficient_derivatives P ht hθ hθ' (hs hp)
  rw [operator_eq P hθ hθ' hs hΩ hp hf hg hl hl',product_derivative P hθ hθ' hs hΩ hp hf hg,
    c₁,c₂,c₃,c₄,c₅,diff_U P f,divU_eq P hθ hθ' hs hΩ hp]
  refine congrArg Complex.ofReal ?_
  rw [div4]
  generalize sliceDiv D (fun r => U P r θ θ') p = d₁
  generalize D.slice p (logGrad D p) (U P p θ θ') = d₂
  generalize diff J f p ((0:ℝ),PhaseSlab.normal P p θ) = d₃
  generalize diff J f p ((0:ℝ),V P p θ θ') = d₄
  generalize diff J g p ((0:ℝ),U P p θ θ') = d₅
  generalize diff J (fun r => tau P r θ) p ((0:ℝ),PhaseSlab.normal P p θ) = d₆
  generalize diff J (fun r => tau P r θ) p ((0:ℝ),V P p θ θ') = d₇
  generalize sliceD D p (fun r => two (chi P r θ')) (U P p θ θ') (fun _ => U P p θ θ') = d₈
  generalize sliceD D p (fun r => one (Xi P r θ')) (U P p θ θ') (fun _ => U P p θ θ') = d₉
  generalize screenD P p θ' (fun r => K P r θ') (U P p θ θ') = e₁
  generalize chi P p θ' (acceleration P p θ θ') (U P p θ θ') = e₂
  generalize Xi P p θ' (acceleration P p θ θ') = e₃
  rw [F]
  generalize sigma P p θ θ' = e₄
  generalize tau P p θ = e₅
  generalize Z P p θ θ' = e₆
  generalize z P p θ θ' = e₇
  generalize K P p θ' = e₈
  generalize q P p θ θ' = x at h₁ ⊢
  generalize sinSq P p θ θ' = y at h₀ ⊢
  generalize s P p θ θ' = w
  field_simp
  ring

end Curvature.Optical.Canonical
