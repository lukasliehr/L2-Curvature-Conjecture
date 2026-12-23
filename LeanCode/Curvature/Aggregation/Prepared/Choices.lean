import Curvature.Aggregation.Prepared.Margins
import Curvature.Aggregation.Prepared.Tests
import Curvature.Aggregation.SignedPrefix.Exterior
import Curvature.Optical.Buffer.Assembly.Choices

/-!
# Common choices for the optical preparation

Definition `st:angular:choices`, the numbers which precede the prefix. The choices of the angular
assembly with the coefficient and phase witnesses at affine radius `3/2` use the seed, the dyadic
radius `R_* = R` and the output cutoff `ι = χ₀` of the prefix. The witnesses `η_ext`, `C_E` of the
exterior lemma are taken at `(K_e,R₀,R₁,B_q)`. Then come the bound of the label interval, `K₁`, the
angular tests, the sizes `η_cap`, `η_broad`, the constants `K_f ≤ K_ch ≤ A` and at the end the
aperture `c_*`. The size of every prefix is at most `η₀`.
-/

open Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space)
open Initial.Annulus (Parameters)
open Optical.Buffer (AssemblyChoices CapChoices Step aperture)
open Optical.Lapse.FixedExterior (ExteriorCutoff)
open Strategy.Provisional (Preparation)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}

/-- The number `c_F` is positive for all assembly choices with `I₀ ≥ 0`. -/
theorem aperture_pos {p : Parameters A} (E : AssemblyChoices p) (hI : 0 ≤ E.I₀) :
    0 < aperture E.toPreparation E.I₀ := by
  have h1 : 0 < √E.par.Λ := Real.sqrt_pos.mpr (zero_lt_one.trans_le E.par.ellipticity)
  have h2 : 0 < 3 * E.R := mul_pos three_pos E.R_pos
  have h3 := Real.pi_pos
  have h4 : 0 < Optical.Buffer.BufferSlab.phaseConst 2 E.par.Λ E.I₀ (3 * E.R) := by
    unfold Optical.Buffer.BufferSlab.phaseConst Optical.Buffer.BufferSlab.outerRadius
      Optical.Buffer.BufferSlab.innerRadius
    positivity
  exact lt_min (by norm_num) (lt_min (by norm_num) (by positivity))

/-- The choices of Definition `st:angular:choices` which precede all prefixes. -/
structure OpticalChoices (p : Parameters A) extends PrefixChoices p where
  /-- The exterior parameters `(Λ_g,K_e,λ,α,(a_m))` with the witnesses `R_b,η_b,(B_ℓ)` and, at
  affine radius `3/2`, `R_ext,η_ph,(C_m)`, the Fourier and heat profiles and the low bounds. -/
  assembly : AssemblyChoices p
  seed_eq : assembly.seed = preparation.seed
  /-- `R_* = R` and `ι = χ₀`. -/
  radius_eq : assembly.R = toPrefixChoices.R
  cutoff_eq : assembly.ι = χ₀
  /-- The affine radius of the initial phase in the face input. -/
  Raff : ℝ
  one_le_Raff : 1 ≤ Raff
  /-- The witnesses `η_ext > 0` and `C_E` of the exterior lemma at `(K_e,R₀,R₁,B_q)`. -/
  Ke : ℝ
  one_le_Ke : 1 ≤ Ke
  Bq : ℝ
  one_le_Bq : 1 ≤ Bq
  exteriorCutoff : ExteriorCutoff (normalEnd R₀) Bq R₁ toPrefixChoices.outer
  ηext : ℝ
  CE : ℝ
  exterior : ExteriorWitness Ke R₀ R₁ Bq ηext CE
  /-- The bound for the length of the interval of physical labels. -/
  labelLength : ℝ
  labelLength_pos : 0 < labelLength
  /-- The angular tests for the list `𝓕` with the upper diameter `d_in` and `c_{*,ang} ≤ c_F`. -/
  tests : AngularTests
  powers_eq : tests.powers = lapseList
  tests_le : tests.c ≤ aperture assembly.toPreparation assembly.I₀
  /-- The sizes of the cap data and of the broad data. -/
  ηcap : ℝ
  ηcap_pos : 0 < ηcap
  ηbroad : ℝ
  ηbroad_pos : 0 < ηbroad
  /-- The section bound `K_f`, the chord constant `K_ch`, the base `A` and `K₁ ≥ K_f`. -/
  Kf : ℝ
  Kch : ℝ
  base : ℝ
  K₁ : ℝ
  face_le : Kf ≤ K₁
  /-- The caps. The diameter `d₀` of the cells is at most `d_in` and `c_* ≤ c_{*,ang}`. -/
  diameter : caps.d₀ ≤ tests.dIn
  aperture_le : caps.c ≤ tests.c
  margins : Margins caps Kf Kch base

namespace OpticalChoices

variable {p : Parameters A} (C : OpticalChoices p)

/-- The largest size `η₀ = min{κ,η_ang,η_cap,η_broad,η_ext}` with `κ = 1/64`. -/
def η₀ : ℝ := min (1/64) (min C.tests.η (min C.ηcap (min C.ηbroad C.ηext)))

/-- `0 < η₀` and `η₀` is at most each of the five numbers. -/
theorem η₀_spec : 0 < C.η₀ ∧ C.η₀ ≤ 1/64 ∧ C.η₀ ≤ C.tests.η ∧ C.η₀ ≤ C.ηcap ∧ C.η₀ ≤ C.ηbroad ∧
    C.η₀ ≤ C.ηext := by
  have h1 := min_le_right (1/64) (min C.tests.η (min C.ηcap (min C.ηbroad C.ηext)))
  have h2 := h1.trans (min_le_right _ _)
  have h3 := h2.trans (min_le_right _ _)
  exact ⟨lt_min (by norm_num) (lt_min C.tests.η_pos (lt_min C.ηcap_pos (lt_min C.ηbroad_pos
    C.exterior.threshold))),min_le_left _ _,h1.trans (min_le_left _ _),h2.trans (min_le_left _ _),
    h3.trans (min_le_left _ _),h3.trans (min_le_right _ _)⟩

/-- The aperture satisfies `0 < c_* ≤ c_{*,ang} ≤ c_F ≤ 1/4`. -/
theorem aperture_mem : C.caps.c ∈ Ioc 0 (aperture C.assembly.toPreparation C.assembly.I₀) ∧
    aperture C.assembly.toPreparation C.assembly.I₀ ≤ 1/4 :=
  ⟨⟨C.caps.c_mem.1,C.aperture_le.trans C.tests_le⟩,min_le_left _ _⟩

/-- The constants `K_f`, `K_ch`, `A`, `K₁` are at least one. -/
theorem one_le : 1 ≤ C.Kf ∧ 1 ≤ C.Kch ∧ 1 ≤ C.base ∧ 1 ≤ C.K₁ :=
  ⟨C.margins.one_le,C.margins.ranges.2.2.1,C.margins.ranges.2.2.2,
    C.margins.one_le.trans C.face_le⟩

/-- The exterior thresholds satisfy `η_ph ≤ η_b ≤ 1`, and the radii satisfy
`2R_b ≤ R_ext ≤ R = 2R₁`. -/
theorem exterior_order : C.assembly.ηE ∈ Ioc 0 C.assembly.ηb ∧ C.assembly.ηb ≤ 1 ∧
    2 * Exterior.radius C.assembly.jb ≤ C.assembly.Rext ∧ C.assembly.Rext ≤ C.R ∧
      3/2 + √C.assembly.par.Λ ≤ C.R :=
  ⟨C.assembly.small,C.assembly.coefficients.small.2,C.assembly.far,
    C.assembly.Rext_le.trans_eq C.radius_eq,C.assembly.affine_le.trans_eq C.radius_eq⟩

/-- The choices of the angular records of `st:fd115-2:notation` for the tests `T`, with the
separation threshold `r_*` of the cap constants. -/
def capChoices (T : AngularTests) : CapChoices := T.capChoices C.caps.one_le_r

/-- The conditions of further tests `T` on the caps, `d₀ ≤ d_in` and `c_* ≤ c_{*,ang}`. -/
def Admits (T : AngularTests) : Prop := C.caps.d₀ ≤ T.dIn ∧ C.caps.c ≤ T.c

theorem admits_tests : C.Admits C.tests := ⟨C.diameter,C.aperture_le⟩

/-- Two tests are admitted if and only if the common minima are admitted. -/
theorem admits_common (T T' : AngularTests) :
    C.Admits (T.common T') ↔ C.Admits T ∧ C.Admits T' := by
  change _ ≤ min _ _ ∧ _ ≤ min _ _ ↔ _
  rw [le_min_iff,le_min_iff]
  exact and_and_and_comm

/-- The choices exist in the prescribed order for every preparation of the prefix, comparison
constant `K` and inner radius `R₀`. All numbers are arbitrary in their ranges. The assembly choices
come first, with the seed of the preparation and a radius larger than `4R₀`. Then the constants of
the exterior lemma and the other numbers are fixed, and after them all sufficiently small apertures
at the threshold `r_*` with every `d₀ ≤ d_in` are admissible. -/
theorem exists_choices (P : Preparation p) (E : AssemblyChoices p) (hs : E.seed = P.seed)
    {K R₀ Raff Ke ℓ Kf Kch B K₁ ηc ηb r : ℝ} (hK : 1 ≤ K) (h₀ : 1 ≤ R₀) (hR : 4 * R₀ < E.R)
    (ha : 1 ≤ Raff) (he : 1 ≤ Ke) (hℓ : 0 < ℓ) (T : AngularTests) (hT : T.powers = lapseList)
    (hc : T.c ≤ aperture E.toPreparation E.I₀) (hηc : 0 < ηc) (hηb : 0 < ηb) (hf : 1 ≤ Kf)
    (hch : Kf ≤ Kch) (hB : Kch ≤ B) (h₁ : Kf ≤ K₁) (hr : 1 ≤ r) :
    ∃ c₂ ∈ Ioc (0:ℝ) (1/8), c₂ ≤ T.c ∧ ∀ κ : CapConstants, κ.r = r → κ.d₀ ≤ T.dIn → κ.c ≤ c₂ →
      ∃ C : OpticalChoices p, (C.preparation = P ∧ C.K = K ∧ C.R₀ = R₀ ∧ C.caps = κ) ∧
        (C.assembly = E ∧ C.Raff = Raff ∧ C.Ke = Ke ∧ C.labelLength = ℓ ∧ C.tests = T) ∧
        C.ηcap = ηc ∧ C.ηbroad = ηb ∧ C.Kf = Kf ∧ C.Kch = Kch ∧ C.base = B ∧ C.K₁ = K₁ := by
  obtain ⟨c₂,h2,h3,h4⟩ := Margins.exists_aperture hf hch hB hr T.c_pos
  refine ⟨c₂,h2,h3,fun κ hκ hd hle => ?_⟩
  have hp := E.R_pos
  have e1 : 2 * (E.R / 2) = E.R := by ring
  obtain ⟨i1,i2,-,i4,i5⟩ := E.ι_spec
  obtain ⟨j1,-,-,j4,j5⟩ := E.ϑ_spec
  let Q : PrefixChoices p :=
    { preparation := P
      K := K
      one_le_K := hK
      R₀ := R₀
      R₁ := E.R / 2
      one_le_R₀ := h₀
      lt_R₁ := by linarith
      dyadic := ⟨E.jR,e1⟩
      χ₀ := E.ι
      smooth := i1
      range := i2
      one := fun x hx => i4 x (hx.trans_eq e1)
      zero := fun x hx => i5 x (by rwa [e1] at hx)
      ϑ := E.ϑ
      radius := 4 * E.R
      larger := by rw [e1]; linarith
      input :=
        { smooth := j1
          near := by
            have hs : ball (0:Space) (3 * E.R) ∈ 𝓝ˢ (tsupport E.ι) := by
              refine isOpen_ball.mem_nhdsSet.mpr ((closure_minimal (fun x hx => ?_)
                isClosed_closedBall).trans (closedBall_subset_ball (by linarith :
                  2 * E.R < 3 * E.R)))
              rw [mem_closedBall_zero_iff]
              by_contra h
              exact hx (i5 x (not_le.mp h).le)
            filter_upwards [hs] with x hx
            exact j4 x (mem_ball_zero_iff.mp hx).le
          support := closure_minimal (fun x hx => by
            rw [mem_closedBall_zero_iff]
            by_contra h
            exact hx (j5 x (not_le.mp h).le)) isClosed_closedBall }
      caps := κ }
  obtain ⟨Bq,hq,hcut⟩ := Q.exists_outer_bound
  obtain ⟨ηe,CE,hw⟩ := exists_exteriorWitness he Q.one_le_R₀ Q.lt_R₁ hq
  exact ⟨{ Q with
    assembly := E
    seed_eq := hs
    radius_eq := e1.symm
    cutoff_eq := rfl
    Raff := Raff
    one_le_Raff := ha
    Ke := Ke
    one_le_Ke := he
    Bq := Bq
    one_le_Bq := hq
    exteriorCutoff := hcut
    ηext := ηe
    CE := CE
    exterior := hw
    labelLength := ℓ
    labelLength_pos := hℓ
    tests := T
    powers_eq := hT
    tests_le := hc
    ηcap := ηc
    ηcap_pos := hηc
    ηbroad := ηb
    ηbroad_pos := hηb
    Kf := Kf
    Kch := Kch
    base := B
    K₁ := K₁
    face_le := h₁
    diameter := hd
    aperture_le := hle.trans h3
    margins := h4 κ hκ hle },⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The assembly choices of the last theorem exist for the seed of every preparation, every tuple of
exterior parameters with starting radius eight, every cutoff profile and all numerical bounds, with
a radius larger than any given number. Their aperture constant is positive. -/
theorem exists_assembly (P : Preparation p) (q : Exterior.Parameters)
    (hq : Exterior.radius q.jIn = 8) (φ : Step) (R₀ : ℝ) {I₀ K₀ Ko : ℝ} (Cc Ks : ℝ) (hI : 0 ≤ I₀)
    (hK : 1 ≤ K₀) (ho : 1 ≤ Ko) : ∃ E : AssemblyChoices p, E.seed = P.seed ∧ E.par = q ∧
      E.step = φ ∧ 4 * R₀ < E.R ∧ E.I₀ = I₀ ∧ E.K₀ = K₀ ∧ E.Ko = Ko ∧ Cc ≤ E.Ccap ∧ Ks ≤ E.Ks ∧
        0 < aperture E.toPreparation E.I₀ := by
  obtain ⟨E,⟨h1,h2,h3⟩,h4,h5,h6,h7,h8,h9⟩ :=
    AssemblyChoices.exists_choices P.seed q hq φ (4 * R₀ + 1) I₀ Cc Ks hK ho
  exact ⟨E,h4,h1,h2,(lt_add_one _).trans_le h3,h5,h6,h7,h8,h9,aperture_pos E (h5 ▸ hI)⟩

end OpticalChoices
end Curvature.Aggregation
