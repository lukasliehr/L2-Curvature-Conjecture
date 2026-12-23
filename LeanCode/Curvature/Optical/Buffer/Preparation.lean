import Curvature.Exterior.Phase
import Curvature.Optical.PreparedInitial.Seed

/-!
# The choices made before a prepared buffer

For `st:fm093-2:prepared-buffer` (4) and (5). The exterior constants, the witnesses of
`st:a16-exterior:coefficients` and of `st:a16-exterior:phase` at affine radius `3/2`, the output
radius `R_*` and the profile of the two cutoffs are fixed together with the cap seed of
`st:fm096-2:cap-seed`. No slab, size or smallness parameter occurs in them. The exterior choices
form a separate structure, since later exterior constants depend on them alone.
-/

open Set
open scoped ContDiff
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space)
open Exterior (radius Coefficients.Witness Phase.Conclusion Phase.cost)
open PreparedInitial (Seed.Choices)

/-- A smooth profile `φ : ℝ → [0,1]`, one on `(-∞,0]` and zero on `[1,∞)`. -/
structure Step where
  φ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ φ
  range : ∀ s, φ s ∈ Icc (0:ℝ) 1
  one : ∀ s ≤ 0, φ s = 1
  zero : ∀ s, 1 ≤ s → φ s = 0

namespace Step

/-- The profile built from the smooth transition of mathlib. -/
def standard : Step where
  φ s := 1 - Real.smoothTransition s
  smooth := contDiff_const.sub Real.smoothTransition.contDiff
  range s := ⟨sub_nonneg.mpr (Real.smoothTransition.le_one s),
    sub_le_self _ (Real.smoothTransition.nonneg s)⟩
  one s hs := by rw [Real.smoothTransition.zero_of_nonpos hs,sub_zero]
  zero s hs := by rw [Real.smoothTransition.one_of_one_le hs,sub_self]

variable (P : Step) {R a : ℝ}

/-- The radial cutoff `x ↦ φ(|x|/R - a)`. -/
def cut (R a : ℝ) (x : Space) : ℝ := P.φ (‖x‖/R - a)

theorem cut_range (x : Space) : P.cut R a x ∈ Icc (0:ℝ) 1 := P.range _

theorem cut_radial (x y : Space) (h : ‖x‖ = ‖y‖) : P.cut R a x = P.cut R a y := by
  rw [cut,cut,h]

theorem cut_one (hR : 0 < R) {x : Space} (hx : ‖x‖ ≤ a*R) : P.cut R a x = 1 :=
  P.one _ (sub_nonpos.mpr ((div_le_iff₀ hR).mpr hx))

theorem cut_zero (hR : 0 < R) {x : Space} (hx : (a+1)*R ≤ ‖x‖) : P.cut R a x = 0 :=
  P.zero _ (le_sub_iff_add_le'.mpr ((le_div_iff₀ hR).mpr hx))

theorem cut_smooth (hR : 0 < R) (ha : 0 < a) : ContDiff ℝ ∞ (P.cut R a) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst hx
    refine (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0:Space) (mul_pos ha hR)] with y hy
    exact P.cut_one hR (mem_ball_zero_iff.mp hy).le
  · exact P.smooth.contDiffAt.comp x
      (((contDiffAt_id.norm ℝ hx).div_const R).sub contDiffAt_const)

end Step

/-- The exterior choices of a prepared buffer. They are fixed before every slab. -/
structure ExteriorChoices where
  /-- The constants `Λ, K_e, λ, α` and the sequence `(a_m)`, with starting radius eight. -/
  par : Exterior.Parameters
  inner : radius par.jIn = 8
  /-- The witnesses `R_b = 2^jb`, `η_b` and `(B_ℓ)` of the coefficient theorem. -/
  jb : ℕ
  ηb : ℝ
  coef : ℕ → ℝ
  coefficients : Coefficients.Witness par jb ηb coef
  /-- The witnesses `R_ext = 2^jE`, `η_ext` and `(C_m)` of the phase proposition at affine
  radius `3/2`. -/
  jE : ℕ
  ηE : ℝ
  C : ℕ → ℝ
  far : 2 * radius jb ≤ radius jE
  small : ηE ∈ Ioc (0:ℝ) ηb
  positive : ∀ m, 1 ≤ m → 0 < C m
  phase : Phase.Conclusion par (3/2) jE ηE C
  /-- The output radius `R_* = 2^jR`. -/
  jR : ℕ
  large : max (radius jE) (3/2 + √par.Λ) ≤ radius jR
  /-- The profile of the cutoffs `ι` and `ϑ`. -/
  step : Step

namespace ExteriorChoices

variable (P : ExteriorChoices)

/-- The radius `R_ext`. -/
def Rext : ℝ := radius P.jE

/-- The output radius `R_*`. -/
def R : ℝ := radius P.jR

theorem Rext_le : P.Rext ≤ P.R := (le_max_left _ _).trans P.large

theorem affine_le : 3/2 + √P.par.Λ ≤ P.R := (le_max_right _ _).trans P.large

theorem R_bounds : 5/2 ≤ P.R := by
  have h : 1 ≤ √P.par.Λ := Real.one_le_sqrt.mpr P.par.ellipticity
  linarith [P.affine_le]

theorem R_pos : 0 < P.R := by linarith [P.R_bounds]

theorem ηE_le_one : P.ηE ≤ 1 := P.small.2.trans P.coefficients.small.2

/-- The output cutoff `ι(x) = φ(|x|/R_* - 1)`. -/
def ι : Space → ℝ := P.step.cut P.R 1

/-- The companion cutoff `ϑ(x) = φ(|x|/R_* - 3)` of the transverse estimates. -/
def ϑ : Space → ℝ := P.step.cut P.R 3

theorem ι_apply (x : Space) : P.ι x = P.step.φ (‖x‖/P.R - 1) := rfl

theorem ϑ_apply (x : Space) : P.ϑ x = P.step.φ (‖x‖/P.R - 3) := rfl

/-- `ι` is a smooth radial cutoff, one for `|x| ≤ R_*` and zero for `|x| ≥ 2R_*`. -/
theorem ι_spec : ContDiff ℝ ∞ P.ι ∧ (∀ x, P.ι x ∈ Icc (0:ℝ) 1) ∧
    (∀ x y, ‖x‖ = ‖y‖ → P.ι x = P.ι y) ∧ (∀ x, ‖x‖ ≤ P.R → P.ι x = 1) ∧
      ∀ x, 2*P.R ≤ ‖x‖ → P.ι x = 0 :=
  ⟨P.step.cut_smooth P.R_pos one_pos,P.step.cut_range,P.step.cut_radial,
    fun _ hx => P.step.cut_one P.R_pos (by rwa [one_mul]),
    fun _ hx => P.step.cut_zero P.R_pos (by rwa [one_add_one_eq_two])⟩

/-- `ϑ` is a smooth radial cutoff, one for `|x| ≤ 3R_*` and zero for `|x| ≥ 4R_*`. In particular
it is one on the support of `ι`. -/
theorem ϑ_spec : ContDiff ℝ ∞ P.ϑ ∧ (∀ x, P.ϑ x ∈ Icc (0:ℝ) 1) ∧
    (∀ x y, ‖x‖ = ‖y‖ → P.ϑ x = P.ϑ y) ∧ (∀ x, ‖x‖ ≤ 3*P.R → P.ϑ x = 1) ∧
      ∀ x, 4*P.R ≤ ‖x‖ → P.ϑ x = 0 :=
  ⟨P.step.cut_smooth P.R_pos three_pos,P.step.cut_range,P.step.cut_radial,
    fun _ hx => P.step.cut_one P.R_pos hx,
    fun _ hx => P.step.cut_zero P.R_pos (by linarith)⟩

theorem ϑ_mul_ι (x : Space) : P.ϑ x * P.ι x = P.ι x := by
  rcases le_total ‖x‖ (2*P.R) with h | h
  · rw [P.ϑ_spec.2.2.2.1 x (by linarith [P.R_pos]),one_mul]
  · rw [P.ι_spec.2.2.2.2 x h,mul_zero]

/-- The exterior choices exist for all exterior constants with starting radius eight, for every
profile and with `R_*` as large as desired. The phase constant `C_m` uses the coefficient bounds
through `B_{m+1}` only, by `Exterior.Phase.cost_congr`. -/
theorem exists_choices (q : Exterior.Parameters) (hq : radius q.jIn = 8) (φ : Step) (R₀ : ℝ) :
    ∃ P : ExteriorChoices, P.par = q ∧ P.step = φ ∧ R₀ ≤ P.R ∧
      P.C = Phase.cost q.ellipticity P.coef := by
  obtain ⟨jb,ηb,D,-,hD⟩ :=
    Exterior.Coefficients.coefficients q.ellipticity q.size q.A (q.nonneg 3)
  have hw := hD q rfl rfl fun _ _ => rfl
  obtain ⟨jE,hj,hs,hC,hP⟩ := Exterior.Phase.phase hw (3/2)
  obtain ⟨jR,hR⟩ := pow_unbounded_of_one_lt (max R₀ (max (radius jE) (3/2 + √q.Λ)))
    (one_lt_two (α := ℝ))
  exact ⟨⟨q,hq,jb,ηb,D q.A,hw,jE,_,_,hj,hs,fun m _ => hC m,hP,jR,
    (le_max_right _ _).trans hR.le,φ⟩,rfl,rfl,(le_max_left _ _).trans hR.le,rfl⟩

end ExteriorChoices

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}

/-- All choices made before a prepared buffer: the exterior choices and the choices of the cap
seed. The latter contain the annulus witnesses, the rotation cover and the graph improvement
witness at the preparation constant. -/
structure Preparation (p : Initial.Annulus.Parameters A) extends ExteriorChoices where
  seed : Seed.Choices p

/-- Preparations exist for given seed choices, exterior constants with starting radius eight and
cutoff profile, with `R_*` as large as desired. -/
theorem Preparation.exists_preparation {p : Initial.Annulus.Parameters A} (s : Seed.Choices p)
    (q : Exterior.Parameters) (hq : radius q.jIn = 8) (φ : Step) (R₀ : ℝ) :
    ∃ P : Preparation p, P.seed = s ∧ P.par = q ∧ P.step = φ ∧ R₀ ≤ P.R ∧
      P.C = Phase.cost q.ellipticity P.coef := by
  obtain ⟨P,h⟩ := ExteriorChoices.exists_choices q hq φ R₀
  exact ⟨⟨P,s⟩,rfl,h⟩

end Curvature.Optical.Buffer
