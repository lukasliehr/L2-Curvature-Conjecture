import Curvature.Optical.Bootstrap.Sharp
import Curvature.Optical.Buffer.Assembly.Record

/-!
# Choices for the angular assembly

`st:fm115-2:assembly-input`. In addition to the choices of `st:a19-angular-heat:setting` the
assembly fixes the threshold and the constant of the physical cap estimates for the prepared seed
and its heat profile, the thresholds of the sharp theorem at `K_s`, and a radius `R_*` above
`(18Λ_gC_gC_e)²`. All of them are chosen before the slab. The physical estimate has one constant
`C_ph` for each of the three cap rows, so `C_cap ≥ 3C_ph` dominates their sum.
-/

open Set
open scoped ContDiff
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The constant `C_ph` of Theorem `st:a16-optical-cap:traces` at the seed and its heat profile. -/
def physicalCost (P : Choices p) : ℝ := (cap_traces P P.heat).choose

/-- The threshold `η_opt` of Theorem `st:a16-optical-cap:traces` at the seed and its heat
profile. -/
def physicalThreshold (P : Choices p) : ℝ := (cap_traces P P.heat).choose_spec.choose

theorem physical_witness (P : Choices p) :
    0 < physicalCost P ∧ 0 < physicalThreshold P ∧ physicalThreshold P ≤ P.threshold ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : StripSelection.Frame) {s : ℝ}
        (Y : Evolution D (P.U D hs B) s), D.d.η.toReal ≤ physicalThreshold P →
          (∀ w x, (Y.input w).regular (0,x)) ∧
          Expansion Y.fields (P.U D hs B) P.heat (physicalCost P) D.d.η.toReal :=
  (cap_traces P P.heat).choose_spec.choose_spec

end Curvature.Optical.InitialCap

namespace Curvature.Optical.Buffer

open Exterior (radius)
open InitialCap (physicalCost physicalThreshold physical_witness)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A}

/-- The choices of `st:fm115-2:assembly-input` before the prefix. The angular cap threshold and the
constant `C_{r₀}` are the functions `angularThreshold` and `capCost` of `depth:common-cap`. -/
structure AssemblyChoices (p : Initial.Annulus.Parameters A) extends FaceChoices p where
  /-- `C_cap` dominates the sum of the constants of the three sharp cap rows. -/
  cap_ge : 3 * physicalCost seed ≤ Ccap
  /-- The witnesses `h_s`, `η_s` and the constant of Theorem `st:a16-sharp:main` at `K_s`. -/
  hs : ℝ
  ηs : ℝ
  sharpCost : ℝ
  sharp : Bootstrap.SharpEstimate.Conclusion seed.fourier seed.heat Ks hs ηs sharpCost
  /-- `R_* ≥ (18Λ_gC_gC_e)²` with `C_g = B₀` and `C_e = K_e+√2`. -/
  radius_ge : (18 * par.Λ * coef 0 * (par.K + √2)) ^ 2 ≤ toFaceChoices.R

/-- The same exterior choices with a larger output radius. -/
def ExteriorChoices.enlarge (P : ExteriorChoices) {j : ℕ} (h : P.jR ≤ j) : ExteriorChoices :=
  { P with
    jR := j
    large := P.large.trans (Exterior.Coefficients.radius_mono h) }

namespace AssemblyChoices

variable (P : AssemblyChoices p)

/-- The order zero coefficient witness `C_g = B₀`. -/
def metricCost : ℝ := P.coef 0

/-- The envelope witness `C_e = K_e+√2`. -/
def envelopeCost : ℝ := P.par.K + √2

theorem costs_pos : 0 < P.metricCost ∧ 1 ≤ P.envelopeCost :=
  ⟨P.coefficients.positive 0,P.par.size.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))⟩

/-- The thresholds of the physical cap, the sharp estimate and the exterior estimates are positive,
and the exterior radii satisfy `2R_b ≤ R_ext ≤ R_*` and `3/2+√Λ_g ≤ R_*`. -/
theorem thresholds : 0 < physicalThreshold P.seed ∧ P.hs ∈ Ioc (0:ℝ) 1 ∧ P.ηs ∈ Ioc (0:ℝ) 1 ∧
    P.ηE ∈ Ioc (0:ℝ) P.ηb ∧ 2 * radius P.jb ≤ P.Rext ∧ P.Rext ≤ P.R ∧ 3/2 + √P.par.Λ ≤ P.R :=
  ⟨(physical_witness P.seed).2.1,P.sharp.ray,P.sharp.data,P.small,P.far,P.Rext_le,P.affine_le⟩

/-- For every cap seed and all exterior choices whose radius satisfies the last condition the
remaining choices exist, for all numerical parameters and with `C_cap` and `K_s` as large as
desired. `C_cap` is taken after the physical witness and the sharp thresholds after `K_s`. -/
theorem exists_extension (s : PreparedInitial.Seed.Choices p) (E : ExteriorChoices)
    (hE : (18 * E.par.Λ * E.coef 0 * (E.par.K + √2)) ^ 2 ≤ E.R) (I₀ C K : ℝ) {K₀ Ko : ℝ}
    (hK : 1 ≤ K₀) (ho : 1 ≤ Ko) : ∃ P : AssemblyChoices p, P.toExteriorChoices = E ∧ P.seed = s ∧
      P.I₀ = I₀ ∧ P.K₀ = K₀ ∧ P.Ko = Ko ∧ C ≤ P.Ccap ∧ K ≤ P.Ks := by
  let C' := max 1 (max C (3 * physicalCost s))
  let K' := max K (max K₀ (max E.par.Λ (√E.par.Λ * C')))
  have hK' : 1 ≤ K' := hK.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨hs,ηs,B,hB⟩ := Bootstrap.SharpEstimate.prepared s hK'
  let Q : InitialCap.CommonChoices p := ⟨⟨E,s⟩,I₀,K₀,hK,C',le_max_left _ _⟩
  let F : FaceChoices p := ⟨Q,Ko,ho,K',le_max_right _ _⟩
  exact ⟨⟨F,(le_max_right _ _).trans (le_max_right _ _),hs,ηs,B,hB,hE⟩,rfl,rfl,rfl,rfl,rfl,
    (le_max_left _ _).trans (le_max_right _ _),le_max_left _ _⟩

/-- The choices exist for all exterior constants with starting radius eight and every cutoff
profile, with `R_*` as large as desired. The radius is taken after the exterior witnesses. -/
theorem exists_choices (s : PreparedInitial.Seed.Choices p) (q : Exterior.Parameters)
    (hq : radius q.jIn = 8) (φ : Step) (R₀ I₀ C K : ℝ) {K₀ Ko : ℝ} (hK : 1 ≤ K₀) (ho : 1 ≤ Ko) :
    ∃ P : AssemblyChoices p, (P.par = q ∧ P.step = φ ∧ R₀ ≤ P.R) ∧ P.seed = s ∧ P.I₀ = I₀ ∧
      P.K₀ = K₀ ∧ P.Ko = Ko ∧ C ≤ P.Ccap ∧ K ≤ P.Ks := by
  obtain ⟨E,hE,hφ,hR,-⟩ := ExteriorChoices.exists_choices q hq φ R₀
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((18 * E.par.Λ * E.coef 0 * (E.par.K + √2)) ^ 2)
    (one_lt_two (α := ℝ))
  let E' := E.enlarge (le_max_left E.jR j)
  have hr : radius j ≤ E'.R := Exterior.Coefficients.radius_mono (le_max_right E.jR j)
  have hr' : E.R ≤ E'.R := Exterior.Coefficients.radius_mono (le_max_left E.jR j)
  obtain ⟨P,hP,h⟩ := exists_extension s E' (hj.le.trans hr) I₀ C K hK ho
  refine ⟨P,?_,h⟩
  rw [hP]
  exact ⟨hE,hφ,hR.trans hr'⟩

end AssemblyChoices
end Curvature.Optical.Buffer
