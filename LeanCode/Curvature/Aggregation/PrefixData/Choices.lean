import Curvature.Aggregation.PrefixData.Caps
import Curvature.Aggregation.SignedPrefix.Choices
import Curvature.AngularCutoff.RadialProfile.Fixed
import Curvature.NormalRecord.Choices
import Curvature.Optical.Buffer.Assembly.Choices

/-!
# The choices of a selected prefix before the multipliers

For `st:zp-s147:prefix-data`. The low choices of the normal record are fixed first, with one heat
profile of order 64 for the preparation and all sections. Then the distortion tolerance, the
thresholds of `η` and `β_w = M²ε`, and the exterior witnesses at a comparison constant
`Λ_g ≥ 2e²` are fixed. The radius `R₀` covers the exterior region controlled by the record, and the
dyadic output radius `R = 2R₁` is chosen after it. The cap parameters of field (4) come last. The
multipliers `C₀`, `M`, `d_*`, the datum, its sign and its size are chosen after all of these.
-/

open Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Aggregation.PrefixData

open Angular (Space)
open AngularCutoff.RadialProfile (fixedInner fixedOuter)
open Exterior (radius radius_pos)
open Initial.Annulus (Parameters)
open NormalRecord (Low exists_low)
open Optical.Buffer (AssemblyChoices ExteriorChoices Preparation Step)
open Optical.Lapse (one_le_prefixRatio prefixParameters prefixRatio)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}

/-- The exterior parameters `(Λ_g,K_e,2,α,(J_i))` of the prefixes with a comparison constant
`Λ_g ≥ 2e²`. -/
def comparedParameters (A : Extension.Classical.Setup c) {Λ : ℝ} (h : prefixRatio ≤ Λ) :
    Exterior.Parameters :=
  { prefixParameters A with
    Λ := Λ
    ellipticity := one_le_prefixRatio.trans h }

/-- At the original comparison constant these are the parameters of the reference prefix. -/
theorem comparedParameters_self (A : Extension.Classical.Setup c) :
    comparedParameters A le_rfl = prefixParameters A := rfl

/-- The profile `φ(s) = smoothTransition(1-s)`. -/
def fixedStep : Step where
  φ s := Real.smoothTransition (1 - s)
  smooth := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  range s := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  one s hs := Real.smoothTransition.one_of_one_le (by linarith)
  zero s hs := Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The choices of fields (1)–(3) before the multipliers. -/
structure BaseChoices (p : Parameters A) where
  /-- The unit-ball preparation, the exterior constants, the profiles and the low bounds of the
  normal record, with `C_prep ≥ 2`. -/
  low : Low p
  /-- The heat profile `n` of the preparation is the prescribed one of order 64. -/
  heat : low.choices.seed.heat = low.choices.seed.strip.dyadic.profiles
  /-- The tolerance of the distortion bound `d_*`. -/
  tolerance : ℝ
  /-- The threshold of `η = C₀Mε`. -/
  optical : ℝ
  /-- The threshold of `β_w = M²ε`. -/
  energy : ℝ
  thresholds : 0 < tolerance ∧ 0 < optical ∧ 0 < energy
  /-- The metric comparison `Λ_g`, at least the comparison `2e²` of the reference prefix. -/
  Λ : ℝ
  ratio_le : prefixRatio ≤ Λ
  /-- The coefficient witnesses and then the phase witnesses at affine radius `3/2`, with
  `R_ext`, `η_ext`, the output radius `R` and the profile of the cutoffs. -/
  ext : ExteriorChoices
  par : ext.par = comparedParameters A ratio_le
  step : ext.step = fixedStep
  R₀ : ℝ
  R₁ : ℝ
  start : ext.Rext ≤ R₀
  /-- `R₀` covers the exterior region `|x| ≥ R_p` controlled by the normal record. -/
  controlled : radius low.exterior.jp ≤ R₀
  lt_R₁ : 2 * R₀ < R₁
  output : ext.R = 2 * R₁
  /-- `R ≥ (18Λ_gC_gC_e)²` with `C_g = B₀` and `C_e = K_e+√2`. -/
  large : (18 * ext.par.Λ * ext.coef 0 * (ext.par.K + √2)) ^ 2 ≤ ext.R

namespace BaseChoices

variable {p : Parameters A} (C : BaseChoices p)

/-- The output radius `R = 2R₁`. -/
def R : ℝ := C.ext.R

/-- The threshold `η_ext` of the phase witnesses. -/
def ηext : ℝ := C.ext.ηE

/-- The output cutoff `χ₀ = ι`. -/
def χ₀ : Space → ℝ := C.ext.ι

/-- The transverse companion `ϑ`. -/
def ϑ : Space → ℝ := C.ext.ϑ

/-- The common heat profile `n`, with its band profile `m`. -/
def profile : Heat.Profiles := C.low.choices.seed.heat

theorem par_eq : C.ext.par.Λ = C.Λ ∧ C.ext.par.K = (prefixParameters A).K ∧
    C.ext.par.slow = 2 ∧ C.ext.par.α = c.α ∧ C.ext.par.A = (prefixParameters A).A ∧
      radius C.ext.par.jIn = 8 := by
  rw [C.par]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by norm_num [comparedParameters,prefixParameters,radius]⟩

/-- The order of the radii: `16 ≤ R_ext ≤ R₀`, `R_b,R_p ≤ R₀`, `2R₀ < R₁`, `R = 2R₁` is dyadic and
is at least `R_ext`, `3/2+√Λ_g` and `(18Λ_gC_gC_e)²`. -/
theorem radii : (16 ≤ C.ext.Rext ∧ C.ext.Rext ≤ C.R₀) ∧
    (radius C.low.exterior.jb ≤ C.R₀ ∧ radius C.low.exterior.jp ≤ C.R₀) ∧
    (2 * C.R₀ < C.R₁ ∧ C.R = 2 * C.R₁ ∧ ∃ m : ℕ, C.R = 2 ^ m) ∧
    max C.ext.Rext (max (3/2 + √C.Λ)
      ((18 * C.Λ * C.ext.coef 0 * ((prefixParameters A).K + √2)) ^ 2)) ≤ C.R := by
  have h₁ := C.ext.coefficients.large
  have h₂ := C.ext.far
  have h₃ := C.low.exterior.outer
  have h₄ := radius_pos C.low.exterior.jb
  refine ⟨⟨?_,C.start⟩,⟨?_,C.controlled⟩,⟨C.lt_R₁,C.output,C.ext.jR,rfl⟩,
    max_le C.ext.Rext_le (max_le ?_ ?_)⟩
  · change 16 ≤ radius C.ext.jE
    linarith
  · linarith [C.controlled]
  · exact C.par_eq.1 ▸ C.ext.affine_le
  · exact C.par_eq.1 ▸ C.par_eq.2.1 ▸ C.large

/-- The thresholds of the exterior witnesses, `0 < η_ext ≤ η_b ≤ 1`. -/
theorem ext_thresholds : 0 < C.ηext ∧ C.ηext ≤ C.ext.ηb ∧ C.ext.ηb ≤ 1 :=
  ⟨C.ext.small.1,C.ext.small.2,C.ext.coefficients.small.2⟩

/-- The cutoffs are `χ₀(x) = φ(|x|/R-1)` and `ϑ(x) = φ(|x|/R-3)` for the profile
`φ(s) = smoothTransition(1-s)` of `st:fd109-6:profiles`. -/
theorem cutoffs : C.χ₀ = fixedInner C.R ∧ C.ϑ = fixedOuter C.R ∧
    (∀ x, C.χ₀ x = Real.smoothTransition (1 - (‖x‖/C.R - 1))) ∧
      ∀ x, C.ϑ x = Real.smoothTransition (1 - (‖x‖/C.R - 3)) := by
  have h₁ (x : Space) : C.χ₀ x = Real.smoothTransition (1 - (‖x‖/C.R - 1)) :=
    congrArg (fun P : Step => P.φ (‖x‖/C.R - 1)) C.step
  have h₂ (x : Space) : C.ϑ x = Real.smoothTransition (1 - (‖x‖/C.R - 3)) :=
    congrArg (fun P : Step => P.φ (‖x‖/C.R - 3)) C.step
  exact ⟨funext h₁,funext h₂,h₁,h₂⟩

/-- Both cutoffs are smooth and radial with values in `[0,1]`. `χ₀` is one for `|x| ≤ R` and zero
for `|x| ≥ 2R`, and `ϑ` is one for `|x| ≤ 3R` and zero for `|x| ≥ 4R`. -/
theorem cutoffs_spec : (ContDiff ℝ ∞ C.χ₀ ∧ ContDiff ℝ ∞ C.ϑ) ∧
    (∀ x, C.χ₀ x ∈ Icc (0:ℝ) 1 ∧ C.ϑ x ∈ Icc (0:ℝ) 1) ∧
    (∀ x y : Space, ‖x‖ = ‖y‖ → C.χ₀ x = C.χ₀ y ∧ C.ϑ x = C.ϑ y) ∧
    (∀ x, ‖x‖ ≤ C.R → C.χ₀ x = 1) ∧ (∀ x, 2 * C.R ≤ ‖x‖ → C.χ₀ x = 0) ∧
    (∀ x, ‖x‖ ≤ 3 * C.R → C.ϑ x = 1) ∧ ∀ x, 4 * C.R ≤ ‖x‖ → C.ϑ x = 0 :=
  ⟨⟨C.ext.ι_spec.1,C.ext.ϑ_spec.1⟩,fun x => ⟨C.ext.ι_spec.2.1 x,C.ext.ϑ_spec.2.1 x⟩,
    fun x y h => ⟨C.ext.ι_spec.2.2.1 x y h,C.ext.ϑ_spec.2.2.1 x y h⟩,C.ext.ι_spec.2.2.2.1,
    C.ext.ι_spec.2.2.2.2,C.ext.ϑ_spec.2.2.2.1,C.ext.ϑ_spec.2.2.2.2⟩

/-- The common profile has order 64 and is the one of the dyadic preparation. Its band profile is
`m(s) = n(s)-n(s/4)/4`. -/
theorem profile_spec : C.profile.N = 64 ∧ C.profile = C.low.choices.seed.strip.dyadic.profiles ∧
    ∀ s, Heat.Profile.band C.profile.n s = C.profile.n s - C.profile.n (s/4) / 4 := by
  refine ⟨?_,C.heat,fun s => ?_⟩
  · rw [profile,C.heat]
    exact C.low.choices.toPreparation.profiles.1
  · change C.profile.n s - 1/4 * C.profile.n (s/4) = _
    ring

/-- The choices of the prepared buffers, with the output radius `R` and `ι = χ₀`. -/
def buffer : Preparation p := ⟨C.ext,C.low.choices.seed⟩

theorem buffer_eq : C.buffer.R = C.R ∧ C.buffer.ι = C.χ₀ ∧ C.buffer.ϑ = C.ϑ ∧
    C.buffer.ηE = C.ηext ∧ C.buffer.par.Λ = C.Λ ∧ C.buffer.seed = C.low.choices.seed :=
  ⟨rfl,rfl,rfl,rfl,C.par_eq.1,rfl⟩

/-- The choices of the angular assembly can be completed at these radii and witnesses, for all
numerical parameters. -/
theorem exists_assembly (I₀ C₁ K : ℝ) {K₀ Ko : ℝ} (hK : 1 ≤ K₀) (ho : 1 ≤ Ko) :
    ∃ P : AssemblyChoices p, P.toExteriorChoices = C.ext ∧ P.seed = C.low.choices.seed ∧
      P.I₀ = I₀ ∧ P.K₀ = K₀ ∧ P.Ko = Ko ∧ C₁ ≤ P.Ccap ∧ K ≤ P.Ks :=
  AssemblyChoices.exists_extension _ C.ext C.large I₀ C₁ K hK ho

/-- The fixed companion `ϑ` is an input cutoff for `χ₀`. -/
theorem isInputCutoff : IsInputCutoff C.χ₀ C.ϑ (4 * C.R) where
  smooth := C.cutoffs_spec.1.2
  near := by
    have hR : 0 < C.R := C.ext.R_pos
    have hs : tsupport C.χ₀ ⊆ closedBall 0 (2 * C.R) :=
      closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr
        (le_of_not_ge fun h => hx (C.cutoffs_spec.2.2.2.2.1 x h))) isClosed_closedBall
    refine Filter.mem_of_superset ((isOpen_ball (x := (0:Space)) (ε := 3 * C.R)).mem_nhdsSet.mpr
      (hs.trans (closedBall_subset_ball (by linarith)))) fun x hx => ?_
    exact C.cutoffs_spec.2.2.2.2.2.1 x (mem_ball_zero_iff.mp hx).le
  support := closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr
    (le_of_not_ge fun h => hx (C.cutoffs_spec.2.2.2.2.2.2 x h))) isClosed_closedBall

/-- The choices of the signed prefixes for a chart comparison `K` and cap constants. -/
def signedChoices {K : ℝ} (hK : 1 ≤ K) (κ : CapConstants) : PrefixChoices p where
  preparation := C.low.choices.toPreparation
  K := K
  one_le_K := hK
  R₀ := C.R₀
  R₁ := C.R₁
  one_le_R₀ := le_trans (by norm_num) (C.radii.1.1.trans C.radii.1.2)
  lt_R₁ := C.lt_R₁
  dyadic := C.output ▸ C.radii.2.2.1.2.2
  χ₀ := C.χ₀
  smooth := C.cutoffs_spec.1.1
  range x := (C.cutoffs_spec.2.1 x).1
  one x hx := C.cutoffs_spec.2.2.2.1 x (hx.trans_eq C.output.symm)
  zero x hx := C.cutoffs_spec.2.2.2.2.1 x (C.radii.2.2.1.2.1 ▸ hx)
  ϑ := C.ϑ
  radius := 4 * C.R
  larger := by
    have h : C.R = 2 * C.R₁ := C.output
    linarith [show 0 < C.R from C.ext.R_pos]
  input := C.isInputCutoff
  caps := κ

end BaseChoices

/-- All choices of a selected prefix before the multipliers. -/
structure Choices (p : Parameters A) (b : CapBounds) extends BaseChoices p where
  cap : CapParameters b

/-- The choices of the signed prefixes at the cap constants of field (4). -/
def Choices.signed {p : Parameters A} {b : CapBounds} (C : Choices p b) : PrefixChoices p :=
  C.signedChoices C.cap.one_le_K C.cap.caps

/-- For every heat profile of order 64, preparations exist that use it in the strips, in the cap
seed and in all sections. -/
theorem exists_common_profile (p : Parameters A) {n : ℝ → ℝ} (hn : Heat.Moments 64 n) :
    ∃ P : Strategy.Provisional.Choices p, P.seed.strip.dyadic.n = n ∧
      P.seed.heat = P.seed.strip.dyadic.profiles := by
  obtain ⟨Q,-,h₁,h₂,-⟩ := Optical.PreparedInitial.Seed.exists_choices p Heat.Bands.Cutoff.standard
    ⟨64,by decide,n,hn⟩ hn Initial.CutoffData.Spatial.standard
  obtain ⟨P,rfl,-⟩ := Strategy.Provisional.exists_choices Q
    ⟨{(0,0),(1,0),(0,1),(1,1),(0,2)},by decide,by decide,by decide,by decide,by decide⟩
    Initial.StripSelection.Frame.standard
  refine ⟨P,h₂,h₁.trans ?_⟩
  have h : P.seed.strip.dyadic.n = n := h₂
  subst h
  rfl

/-- The base choices exist for all low choices with a common profile, all positive thresholds and
every comparison constant `Λ_g ≥ 2e²`, with `R₀` as large as desired. The output radius is chosen
after `R₀` and the exterior witnesses. -/
theorem exists_baseChoices {p : Parameters A} (L : Low p)
    (hL : L.choices.seed.heat = L.choices.seed.strip.dyadic.profiles) {t o e Λ : ℝ}
    (ht : 0 < t ∧ 0 < o ∧ 0 < e) (hΛ : prefixRatio ≤ Λ) (r : ℝ) :
    ∃ C : BaseChoices p, C.low = L ∧ C.tolerance = t ∧ C.optical = o ∧ C.energy = e ∧ C.Λ = Λ ∧
      r ≤ C.R₀ := by
  obtain ⟨E,hE,hφ,-,-⟩ := ExteriorChoices.exists_choices (comparedParameters A hΛ)
    (by norm_num [comparedParameters,prefixParameters,radius]) fixedStep 0
  let R₀ := max r (max E.Rext (radius L.exterior.jp))
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt
    (max (4 * R₀) ((18 * E.par.Λ * E.coef 0 * (E.par.K + √2)) ^ 2)) (one_lt_two (α := ℝ))
  let F := E.enlarge (le_max_left E.jR j)
  have hr : radius j ≤ F.R := Exterior.Coefficients.radius_mono (le_max_right E.jR j)
  have h₁ : 4 * R₀ < F.R := ((le_max_left _ _).trans_lt hj).trans_le hr
  exact ⟨⟨L,hL,t,o,e,ht,Λ,hΛ,F,hE,hφ,R₀,F.R/2,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),by linarith,by ring,
    ((le_max_right _ _).trans hj.le).trans hr⟩,rfl,rfl,rfl,rfl,rfl,le_max_left _ _⟩

/-- All choices exist: the base choices with any cap parameters. -/
theorem exists_choices (p : Parameters A) (b : CapBounds) {t o e Λ : ℝ}
    (ht : 0 < t ∧ 0 < o ∧ 0 < e) (hΛ : prefixRatio ≤ Λ) (r : ℝ) :
    ∃ C : Choices p b, C.tolerance = t ∧ C.optical = o ∧ C.energy = e ∧ C.Λ = Λ ∧ r ≤ C.R₀ := by
  obtain ⟨n,hn⟩ := Heat.profile_exists 64
  obtain ⟨P,-,hP⟩ := exists_common_profile p hn
  obtain ⟨L,rfl,-⟩ := exists_low P default le_rfl le_rfl le_rfl le_rfl
  obtain ⟨C,-,h⟩ := exists_baseChoices L hP ht hΛ r
  obtain ⟨Q,-⟩ := exists_capParameters b (K := max 1 b.comparison) (le_max_left _ _)
    (le_max_right _ _) (le_max_left _ b.base) (le_max_right _ _) le_rfl ⟨one_pos,le_rfl⟩
  exact ⟨⟨C,Q⟩,h⟩

end Curvature.Aggregation.PrefixData
