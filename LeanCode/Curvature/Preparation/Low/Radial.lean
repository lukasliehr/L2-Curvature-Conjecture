import Curvature.Aggregation.PrefixData.Domain
import Curvature.Aggregation.SignedPrefix.Exterior

/-!
# One exterior radius and all cutoff profiles

Lemma `st:ff208-1:exterior`. The exterior constants `k` of `st:a20-reference-unit:exterior` contain
the coefficient witnesses `R_b,η_b,(B_ℓ)` and, at the same parameters and affine radius `3/2`, the
phase witnesses `R_p,η_p,(C_m)`. The radial choices of `st:zp-s147:prefix-data` (3) use these two
tuples in the prepared buffers. They consist of the radii `R₀ ≥ R_p` and `R = 2R₁`, the fixed
profile of the cutoffs, the witnesses of the seed bound and a bound of `1-χ₀` through order four.
They depend on the extension, the annulus family and the choices of the seed. The low numbers of the
normal record, the thresholds, the multipliers and the datum are chosen after them.
-/

open Metric Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Preparation

open Aggregation (CapConstants PrefixChoices exists_capConstants normalEnd)
open Aggregation.PrefixData (BaseChoices DomainChoices fixedStep)
open Angular (Space Sphere)
open AngularCutoff.RadialProfile (fixedInner fixedOuter)
open Exterior (radius radius_pos)
open Extension.Classical.Final (extensionConstant)
open Initial.Annulus (CutoffInput Parameters)
open Initial.SelectedAngular (roundSize)
open Initial.StripSelection (Frame)
open NormalRecord (Low)
open Optical.Buffer (AssemblyChoices ExteriorChoices SeedBound.Witness Step)
open Optical.Lapse (NormalData ReferenceBounds ReferenceConstants prefixCost prefixParameters
  prefixRatio)
open Optical.Lapse.FixedExterior (ExteriorCutoff)
open Optical.PreparedInitial (Seed.Choices)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The radial choices of `st:zp-s147:prefix-data` (3) over the exterior constants `k` and the seed
choices `P`, with the seed bound of `st:gp2-s147-buffer:seed`. -/
structure RadialChoices (k : ReferenceConstants A) (P : Seed.Choices p) where
  /-- The exponent of the seed geometry. -/
  exponent : ℝ
  exponent_mem : exponent ∈ Ioo (0:ℝ) (1/2)
  /-- The witnesses of the seed bound, with the threshold `a_seed` and `I₀ = C_seed`. -/
  seed : SeedBound.Witness P
  /-- The exterior choices of the prepared buffers, at the parameters `(2e²,K_e,2,α,(C_i^ann/2))`
  of the exterior lemma. -/
  ext : ExteriorChoices
  par : ext.par = prefixParameters A
  /-- The coefficient witnesses are those of `k`. -/
  coefficients : ext.jb = k.jb ∧ ext.ηb = k.ηb ∧ ext.coef = k.B
  /-- The phase witnesses at affine radius `3/2` are those of `k`, so `R_ext = R_p` and
  `η_ext = η_p`. -/
  phase : ext.jE = k.jp ∧ ext.ηE = k.ηp ∧ ext.C = k.Cq
  /-- The profile of the cutoffs is `φ(s) = smoothTransition(1-s)`. -/
  step : ext.step = fixedStep
  R₀ : ℝ
  R₁ : ℝ
  start : radius k.jp ≤ R₀
  lt_R₁ : 2 * R₀ < R₁
  output : ext.R = 2 * R₁
  /-- `R ≥ (18Λ_gC_gC_e)²` with `C_g = B₀` and `C_e = K_e+√2`. -/
  large : (18 * ext.par.Λ * ext.coef 0 * (ext.par.K + √2)) ^ 2 ≤ ext.R
  /-- The bound of `1-χ₀` and its partial derivatives through order four. -/
  Bq : ℝ
  one_le_Bq : 1 ≤ Bq
  outer : ExteriorCutoff (normalEnd R₀) Bq R₁ fun x => ((1 - ext.ι x : ℝ) : ℂ)

namespace RadialChoices

variable {k : ReferenceConstants A} {P : Seed.Choices p} (Q : RadialChoices k P)

/-- The dyadic output radius `R = 2R₁`. -/
def R : ℝ := Q.ext.R

/-- The choices of the prepared buffers, with the output radius `R`. -/
def buffer : Optical.Buffer.Preparation p := ⟨Q.ext,P⟩

theorem R_pos : 0 < Q.R := Q.ext.R_pos

/-- The exterior parameters `Λ_g = 2e²`, `K_e = max(1,B,3√C_ext⁰)`, `λ = 2`, the extension exponent
`α ∈ (0,1/4)` and `A_i = C_i^ann/2 > 0`, with starting radius eight. -/
theorem parameters : Q.ext.par.Λ = 2 * Real.exp 2 ∧
    Q.ext.par.K = max 1 (max prefixCost (3 * √(extensionConstant A.C_low))) ∧
    Q.ext.par.slow = 2 ∧ (Q.ext.par.α = c.α ∧ Q.ext.par.α ∈ Ioo (0:ℝ) (1/4)) ∧
    (∀ i, Q.ext.par.A i = 1/2 * A.Cann i ∧ 0 < Q.ext.par.A i) ∧ radius Q.ext.par.jIn = 8 := by
  refine ⟨?_,?_,?_,?_,?_,Q.ext.inner⟩ <;> rw [Q.par]
  · rfl
  · rfl
  · rfl
  · exact ⟨rfl,c.α_range⟩
  · exact fun i => ⟨rfl,mul_pos (by norm_num) (A.ann_pos i)⟩

/-- The comparison constant `Λ_g = 2e²` covers the comparison two. -/
theorem two_le_ratio : 2 ≤ Q.ext.par.Λ := by
  rw [Q.parameters.1]
  linarith [Real.one_le_exp (zero_le_two (α := ℝ))]

/-- The radii: `16 ≤ 2R_b ≤ R_ext = R_p ≤ R₀`, `2R₀ < R₁`, `R = 2R₁` is dyadic and is at least
`R_ext`, `3/2+√Λ_g` and `(18Λ_gC_gC_e)²` with `C_g = B₀`, `C_e = K_e+√2`. -/
theorem radii : (16 ≤ 2 * radius k.jb ∧ 2 * radius k.jb ≤ radius k.jp ∧
      Q.ext.Rext = radius k.jp ∧ radius k.jp ≤ Q.R₀) ∧
    (2 * Q.R₀ < Q.R₁ ∧ Q.R = 2 * Q.R₁ ∧ 4 * Q.R₀ < Q.R ∧ ∃ m : ℕ, Q.R = 2 ^ m) ∧
    max Q.ext.Rext (max (3/2 + √prefixRatio)
      ((18 * prefixRatio * k.B 0 * ((prefixParameters A).K + √2)) ^ 2)) ≤ Q.R := by
  have h₁ : Q.R = 2 * Q.R₁ := Q.output
  refine ⟨⟨k.inner,k.outer,congrArg radius Q.phase.1,Q.start⟩,
    ⟨Q.lt_R₁,h₁,by linarith [Q.lt_R₁],Q.ext.jR,rfl⟩,max_le Q.ext.Rext_le (max_le ?_ ?_)⟩
  · have h := Q.ext.affine_le
    rwa [Q.par] at h
  · have h := Q.large
    rwa [Q.par,Q.coefficients.2.2] at h

theorem one_le_R₀ : 1 ≤ Q.R₀ := by
  obtain ⟨h₁,h₂,-,h₃⟩ := Q.radii.1
  linarith

/-- The thresholds `0 < η_ext = η_p ≤ η_b ≤ 1` of the exterior witnesses. -/
theorem thresholds : Q.ext.ηE = k.ηp ∧ 0 < Q.ext.ηE ∧ Q.ext.ηE ≤ Q.ext.ηb ∧ Q.ext.ηb = k.ηb ∧
    Q.ext.ηb ≤ 1 :=
  ⟨Q.phase.2.1,Q.ext.small.1,Q.ext.small.2,Q.coefficients.2.1,Q.ext.coefficients.small.2⟩

/-- The two tuples are witnesses of `st:a16-exterior:coefficients` and, at the same coefficient
witnesses and affine radius `3/2`, of `st:a16-exterior:phase`. -/
theorem witnesses : Exterior.Coefficients.Witness (prefixParameters A) k.jb k.ηb k.B ∧
    Exterior.Phase.Conclusion (prefixParameters A) (3/2) k.jp k.ηp k.Cq ∧
    (∀ m, 0 < k.B m) ∧ ∀ m, 0 < k.Cq m :=
  ⟨k.witness,k.phase_witness,k.witness.positive,k.Cq_pos⟩

/-! ### The cutoffs -/

/-- The cutoffs are `χ₀(x) = φ(|x|/R-1)` and `ϑ(x) = φ(|x|/R-3)`, the fixed profiles of
`st:fd109-6:profiles`. -/
theorem cutoffs : Q.ext.ι = fixedInner Q.R ∧ Q.ext.ϑ = fixedOuter Q.R ∧
    (∀ x, Q.ext.ι x = Real.smoothTransition (1 - (‖x‖/Q.R - 1))) ∧
      ∀ x, Q.ext.ϑ x = Real.smoothTransition (1 - (‖x‖/Q.R - 3)) := by
  have h₁ (x : Space) : Q.ext.ι x = Real.smoothTransition (1 - (‖x‖/Q.R - 1)) :=
    congrArg (fun P : Step => P.φ (‖x‖/Q.R - 1)) Q.step
  have h₂ (x : Space) : Q.ext.ϑ x = Real.smoothTransition (1 - (‖x‖/Q.R - 3)) :=
    congrArg (fun P : Step => P.φ (‖x‖/Q.R - 3)) Q.step
  exact ⟨funext h₁,funext h₂,h₁,h₂⟩

/-- Smoothness, range and plateaus of `χ₀` and `ϑ`. -/
theorem cutoffs_spec : (ContDiff ℝ ∞ Q.ext.ι ∧ ContDiff ℝ ∞ Q.ext.ϑ) ∧
    (∀ x, Q.ext.ι x ∈ Icc (0:ℝ) 1 ∧ Q.ext.ϑ x ∈ Icc (0:ℝ) 1) ∧
    (∀ x, ‖x‖ ≤ Q.R → Q.ext.ι x = 1) ∧ (∀ x, 2 * Q.R ≤ ‖x‖ → Q.ext.ι x = 0) ∧
    (∀ x, ‖x‖ ≤ 3 * Q.R → Q.ext.ϑ x = 1) ∧ ∀ x, 4 * Q.R ≤ ‖x‖ → Q.ext.ϑ x = 0 :=
  ⟨⟨Q.ext.ι_spec.1,Q.ext.ϑ_spec.1⟩,fun x => ⟨Q.ext.ι_spec.2.1 x,Q.ext.ϑ_spec.2.1 x⟩,
    Q.ext.ι_spec.2.2.2.1,Q.ext.ι_spec.2.2.2.2,Q.ext.ϑ_spec.2.2.2.1,Q.ext.ϑ_spec.2.2.2.2⟩

/-- The radius `R_K = 3R` of the buffer in which the errors are absorbed. -/
def bufferRadius : ℝ := 3 * Q.R

/-- The companion `ϖ = χ_{5R/2,3R}` of `st:fd093-1:profiles`. -/
def companion : Space → ℝ := Optical.Buffer.cutoff (5 * Q.R / 2) Q.bufferRadius

/-- The companion is smooth with values in `[0,1]`, it is one for `|x| ≤ 5R/2` and supported in
`|x| ≤ R_K`. It is one near the support of `χ₀`, since `2R < 5R/2 < 3R`, and `4R₁ < R_K`. -/
theorem companion_spec : ContDiff ℝ ∞ Q.companion ∧ (∀ x, Q.companion x ∈ Icc (0:ℝ) 1) ∧
    (∀ x, ‖x‖ ≤ 5 * Q.R / 2 → Q.companion x = 1) ∧
    tsupport Q.companion ⊆ closedBall 0 Q.bufferRadius ∧
    (∀ᶠ x in 𝓝ˢ (tsupport Q.ext.ι), Q.companion x = 1) ∧ 4 * Q.R₁ < Q.bufferRadius := by
  have hR := Q.R_pos
  have h₁ : 0 < 5 * Q.R / 2 := by positivity
  have h₂ : 5 * Q.R / 2 < Q.bufferRadius := by
    unfold bufferRadius
    linarith
  have h₃ : ∀ x, ‖x‖ ≤ 5 * Q.R / 2 → Q.companion x = 1 := fun x hx =>
    Optical.Buffer.cutoff_one h₁ h₂ (mem_closedBall_zero_iff.mpr hx)
  have h₄ : tsupport Q.ext.ι ⊆ closedBall 0 (2 * Q.R) := closure_minimal
    (fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_ge fun h =>
      hx (Q.cutoffs_spec.2.2.2.1 x h))) isClosed_closedBall
  refine ⟨Optical.Buffer.cutoff_smooth _ _,Optical.Buffer.cutoff_mem _ _,h₃,
    Optical.Buffer.cutoff_support h₁ h₂,?_,?_⟩
  · refine Filter.mem_of_superset (isOpen_ball.mem_nhdsSet.mpr
      (h₄.trans (closedBall_subset_ball (by linarith : 2 * Q.R < 5 * Q.R / 2)))) fun x hx => ?_
    exact h₃ x (mem_ball_zero_iff.mp hx).le
  · have h : Q.R = 2 * Q.R₁ := Q.output
    unfold bufferRadius
    linarith

/-! ### The seed -/

/-- The upper bound `min(η₁,ε_g,a_seed)` of the cap sizes. -/
def capBound : ℝ := min p.η₁ (min P.threshold Q.seed.threshold)

/-- The bound of the cap sizes is positive, and `I₀ = C_seed ≥ 1`. For every cap datum of size at
most this bound the selected seed is within `I₀` of the scalar product in `C²(S²)`. -/
theorem seed_spec : 0 < Q.capBound ∧ 1 ≤ Q.seed.C ∧
    ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : Frame),
      D.d.η.toReal ≤ Q.capBound → ∀ x,
        roundSize (fun z : Space × Sphere => P.U D hs B z - ⟪z.1,(z.2 : Space)⟫) x ≤
          ENNReal.ofReal Q.seed.C :=
  ⟨lt_min p.eta_range.1 (lt_min P.threshold_pos Q.seed.threshold_mem.1),Q.seed.one_le_C,
    fun D hs B h => Q.seed.remainder_le D hs B
      (h.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- The angular assembly can be completed at these exterior choices and this seed, with the seed
bound `I₀ = C_seed` and all numerical parameters. -/
theorem exists_assembly (C₁ K : ℝ) {K₀ Ko : ℝ} (hK : 1 ≤ K₀) (ho : 1 ≤ Ko) :
    ∃ E : AssemblyChoices p, E.toExteriorChoices = Q.ext ∧ E.seed = P ∧ E.I₀ = Q.seed.C ∧
      E.K₀ = K₀ ∧ E.Ko = Ko ∧ C₁ ≤ E.Ccap ∧ K ≤ E.Ks :=
  AssemblyChoices.exists_extension P Q.ext Q.large Q.seed.C C₁ K hK ho

end RadialChoices

/-! ### The choices of a selected prefix -/

namespace RadialChoices

variable {L : Low p} (Q : RadialChoices L.exterior L.choices.seed)
  (heat : L.choices.seed.heat = L.choices.seed.strip.dyadic.profiles) {t o e : ℝ}
  (h : 0 < t ∧ 0 < o ∧ 0 < e)

/-- Fields (1)–(3) of `st:zp-s147:prefix-data` before the multipliers, for low choices with the
exterior constants and the seed of the radial choices, and positive thresholds. -/
def base : BaseChoices p where
  low := L
  heat := heat
  tolerance := t
  optical := o
  energy := e
  thresholds := h
  Λ := prefixRatio
  ratio_le := le_rfl
  ext := Q.ext
  par := Q.par
  step := Q.step
  R₀ := Q.R₀
  R₁ := Q.R₁
  start := (congrArg radius Q.phase.1).trans_le Q.start
  controlled := Q.start
  lt_R₁ := Q.lt_R₁
  output := Q.output
  large := Q.large

/-- The parameters of the conditional optical domain, with the same seed bound and exponent. -/
def domain {K : ℝ} (hK : 1 ≤ K) : DomainChoices p where
  toBaseChoices := Q.base heat h
  ratio := rfl
  exponent := Q.exponent
  exponent_mem := Q.exponent_mem
  seed := Q.seed
  Cbr := K
  one_le_Cbr := hK

/-- The radii, cutoffs, the companion and the buffer are the ones of the radial choices. -/
theorem domain_eq {K : ℝ} (hK : 1 ≤ K) : (Q.domain heat h hK).ext = Q.ext ∧
    (Q.domain heat h hK).R = Q.R ∧ (Q.domain heat h hK).χ₀ = Q.ext.ι ∧
    (Q.domain heat h hK).ϑ = Q.ext.ϑ ∧ (Q.domain heat h hK).ψ = Q.companion ∧
    (Q.domain heat h hK).buffer = Q.buffer := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The bound `B_q` serves the exterior cutoff of the signed prefixes of these choices. -/
theorem exteriorCutoff {K : ℝ} (hK : 1 ≤ K) (κ : CapConstants) :
    ExteriorCutoff (normalEnd ((Q.base heat h).signedChoices hK κ).R₀) Q.Bq
      ((Q.base heat h).signedChoices hK κ).R₁ ((Q.base heat h).signedChoices hK κ).outer := Q.outer

end RadialChoices

/-! ### Existence -/

/-- A bound of `1-ι` and its derivatives through order four, for exterior choices with
`4R₀ < R_*`. -/
theorem exists_outer (P : Seed.Choices p) (E : ExteriorChoices) {R₀ : ℝ} (h₀ : 1 ≤ R₀)
    (h : 4 * R₀ < E.R) : ∃ B : ℝ, 1 ≤ B ∧
      ExteriorCutoff (normalEnd R₀) B (E.R/2) fun x => ((1 - E.ι x : ℝ) : ℂ) := by
  obtain ⟨T,-⟩ := Strategy.Provisional.exists_preparation P
    ⟨{(0,0),(1,0),(0,1),(1,1),(0,2)},by decide,by decide,by decide,by decide,by decide⟩
    Frame.standard
  obtain ⟨κ,-⟩ := exists_capConstants (c := 1/8) (c₀ := 1) (r := 1) (d₀ := 1/4) (by norm_num)
    (by norm_num) le_rfl (by norm_num)
  have hR := E.R_pos
  have e₁ : 2 * (E.R/2) = E.R := by ring
  obtain ⟨i₁,i₂,-,i₄,i₅⟩ := E.ι_spec
  obtain ⟨j₁,-,-,j₄,j₅⟩ := E.ϑ_spec
  have hs : tsupport E.ι ⊆ closedBall 0 (2 * E.R) := closure_minimal
    (fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_ge fun h => hx (i₅ x h)))
    isClosed_closedBall
  let C : PrefixChoices p :=
    { preparation := T
      K := 1
      one_le_K := le_rfl
      R₀ := R₀
      R₁ := E.R/2
      one_le_R₀ := h₀
      lt_R₁ := by linarith
      dyadic := ⟨E.jR,e₁⟩
      χ₀ := E.ι
      smooth := i₁
      range := i₂
      one := fun x hx => i₄ x (hx.trans_eq e₁)
      zero := fun x hx => i₅ x (by rwa [e₁] at hx)
      ϑ := E.ϑ
      radius := 4 * E.R
      larger := by rw [e₁]; linarith
      input :=
        { smooth := j₁
          near := Filter.mem_of_superset (isOpen_ball.mem_nhdsSet.mpr
            (hs.trans (closedBall_subset_ball (by linarith : 2 * E.R < 3 * E.R)))) fun x hx =>
              j₄ x (mem_ball_zero_iff.mp hx).le
          support := closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr
            (le_of_not_ge fun h => hx (j₅ x h))) isClosed_closedBall }
      caps := κ }
  exact C.exists_outer_bound

/-- The radial choices exist for all exterior constants, all seed choices, every exponent in
`(0,1/2)` and every dyadic inner radius `R₀ ≥ R_p`. The output radius is chosen after them. -/
theorem exists_radialChoices (k : ReferenceConstants A) (P : Seed.Choices p) {β : ℝ}
    (hβ : β ∈ Ioo (0:ℝ) (1/2)) {j₀ : ℕ} (hj : k.jp ≤ j₀) :
    ∃ Q : RadialChoices k P, Q.exponent = β ∧ Q.R₀ = radius j₀ := by
  obtain ⟨W⟩ := Optical.Buffer.SeedBound.exists_witness P hβ
  let q := prefixParameters A
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt (max (4 * radius j₀) (max (3/2 + √q.Λ)
    ((18 * q.Λ * k.B 0 * (q.K + √2)) ^ 2))) (one_lt_two (α := ℝ))
  have h₀ : radius k.jp ≤ radius j₀ := Exterior.Coefficients.radius_mono hj
  have h₁ : 4 * radius j₀ < radius j := (le_max_left _ _).trans_lt h
  have h₂ : 3/2 + √q.Λ ≤ radius j :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans h.le
  have h₃ : (18 * q.Λ * k.B 0 * (q.K + √2)) ^ 2 ≤ radius j :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans h.le
  have h₄ : 1 ≤ radius j₀ := one_le_pow₀ one_le_two
  let E : ExteriorChoices :=
    { par := q
      inner := by norm_num [q,prefixParameters,radius]
      jb := k.jb
      ηb := k.ηb
      coef := k.B
      coefficients := k.witness
      jE := k.jp
      ηE := k.ηp
      C := k.Cq
      far := k.outer
      small := ⟨k.thresholds.1.trans_le k.thresholds.2.1,k.thresholds.2.2.1⟩
      positive := fun m _ => k.Cq_pos m
      phase := k.phase_witness
      jR := j
      large := max_le (h₀.trans (by linarith)) h₂
      step := fixedStep }
  obtain ⟨B,hB,hq⟩ := exists_outer P E h₄ h₁
  exact ⟨⟨β,hβ,W,E,rfl,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,radius j₀,E.R/2,h₀,
    by change 2 * radius j₀ < radius j/2; linarith,by ring,h₃,B,hB,hq⟩,rfl,rfl⟩

/-- **Lemma** `st:ff208-1:exterior`. The extension choices `A` with their full bounds, the annulus
family `p`, the choices `P` of the seed lemma and the exponent `β` are fixed. There are exterior
constants `k` with the conclusion of `st:a20-reference-unit:exterior`, and radial choices with the
coefficient and phase witnesses of `k` at affine radius `3/2`. They depend on these choices only.
The inner radius is the dyadic number `R₀ = R_p`. The radii, the cutoff profiles, the companion with
`R_K = 3R` and the seed bound are described by `RadialChoices.radii`, `cutoffs`, `cutoffs_spec`,
`companion_spec` and `seed_spec`. -/
theorem exterior_radius (P : Seed.Choices p) {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (1/2)) :
    ∃ k : ReferenceConstants A,
      (∀ {Z : Extension.Classical.ReferenceData A} {τ ε s m : ℝ} {D : NormalData s m},
        Optical.Lapse.ReferenceSlab Z τ ε D → ∀ d ∈ Icc 0 k.d₀,
          D.distortion ≤ ENNReal.ofReal d → m ≤ k.m₀ → ReferenceBounds k D) ∧
      ∃ Q : RadialChoices k P, Q.exponent = β ∧ Q.R₀ = radius k.jp := by
  obtain ⟨k,hk⟩ := Optical.Lapse.reference_exterior A
  exact ⟨k,hk,exists_radialChoices k P hβ le_rfl⟩

end Curvature.Preparation
