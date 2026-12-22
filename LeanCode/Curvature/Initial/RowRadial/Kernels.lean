import Curvature.Initial.RowRadial.Product

/-!
# Masked kernels and polar exchanges

Apply the frequency and angular masks before Fubini, so no
measurability of a coefficient away from its two caps is
required. Each partial substitution retains the full joint
integrability of the resulting kernel.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowRadial
open Angular (Sphere Space σ)
open DiagonalCaps (Geometry Caps Side)
open StructuredSymbol (Pair)
open Inversion (Seed)
open CompactPair (Coefficient Admissible wave frequencies)
open Coarea.Polar (radial)
open Differentiate (unit normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


section Borel
variable {A : Caps} (D : Side A) (f : D.inputs)
variable {X : Type*} [MeasurableSpace X] {u : Seed} {x ξ : X → Space} {w : X → Sphere}

theorem pulse_measurable (hu : Measurable u) (hx : Measurable x) (hξ : Measurable ξ) :
    Measurable (fun z => pulse D f u (x z) (ξ z)) :=
  ((quotient_measurable D f).comp hξ).mul (CompactPair.measurable_wave hu hx hξ)

private theorem measured_comp {F : Sphere → ℝ → ℂ}
    (hF : Measurable (fun z : ℝ × Sphere => F z.2 z.1)) (hu : Measurable u)
    (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun z => F (w z) (u (x z,w z))) :=
  hF.comp ((hu.comp (hx.prodMk hw)).prodMk hw)

theorem ray_measurable (hu : Measurable u) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun z => ray D f u (x z) (w z)) :=
  measured_comp (F := profile D f) (profile_measurable D f) hu hx hw

end Borel

open CompactPair (onRegion ae_spectral region)

variable (P : Pair) (f : P.pair.left.inputs) (g : P.pair.right.inputs)
    {M : Coefficient}
local notation "L" => P.pair.left
local notation "R" => P.pair.right
local notation "μ" => P.G.volumeG
local notation "U" => P.G.u

local notation "dξ" => volume.restrict P.pair.left.spectral
local notation "dζ" => volume.restrict P.pair.right.spectral
local notation "dω" => σ.restrict P.pair.left.cap
local notation "dν" => σ.restrict P.pair.right.cap


def raw (M : Coefficient) (ξ ζ x : Space) :=
  pulse L f U x ξ * star (pulse R g U x ζ) * onRegion P M (x,unit ξ,unit ζ)

def keepLeft (M : Coefficient) (z : Sphere) (ξ x : Space) :=
  star (ray R g U x z) * (pulse L f U x ξ * onRegion P M (x,unit ξ,z))

def keepRight (M : Coefficient) (w : Sphere) (ζ x : Space) :=
  ray L f U x w * (star (pulse R g U x ζ) * onRegion P M (x,w,unit ζ))

def angular (M : Coefficient) (w z : Sphere) (x : Space) :=
  ray L f U x w * star (ray R g U x z) * onRegion P M (x,w,z)

theorem measurable_raw (h : Admissible P M) : Measurable (pack (raw P f g M)) :=
  let hu := P.phase_smooth.continuous.measurable
  let hv := Differentiate.unit_measurable
  ((pulse_measurable L f hu measurable_snd measurable_fst.fst).mul
    (Complex.conjCLE.continuous.measurable.comp
      (pulse_measurable R g hu measurable_snd measurable_fst.snd))).mul
    (h.borel.comp (measurable_snd.prodMk
      ((hv.comp measurable_fst.fst).prodMk (hv.comp measurable_fst.snd))))

theorem measurable_keepLeft (h : Admissible P M) : Measurable (pack (keepLeft P f g M)) :=
  let hu := P.phase_smooth.continuous.measurable
  let hv := Differentiate.unit_measurable
  (Complex.conjCLE.continuous.measurable.comp
    (ray_measurable R g hu measurable_snd measurable_fst.fst)).mul
    ((pulse_measurable L f hu measurable_snd measurable_fst.snd).mul
      (h.borel.comp (measurable_snd.prodMk
        ((hv.comp measurable_fst.snd).prodMk measurable_fst.fst))))

theorem measurable_keepRight (h : Admissible P M) : Measurable (pack (keepRight P f g M)) :=
  let hu := P.phase_smooth.continuous.measurable
  let hv := Differentiate.unit_measurable
  (ray_measurable L f hu measurable_snd measurable_fst.fst).mul
    ((Complex.conjCLE.continuous.measurable.comp
      (pulse_measurable R g hu measurable_snd measurable_fst.snd)).mul
        (h.borel.comp (measurable_snd.prodMk
          (measurable_fst.fst.prodMk (hv.comp measurable_fst.snd)))))

theorem measurable_angular (h : Admissible P M) : Measurable (pack (angular P f g M)) :=
  let hu := P.phase_smooth.continuous.measurable
  ((ray_measurable L f hu measurable_snd measurable_fst.fst).mul
    (Complex.conjCLE.continuous.measurable.comp
      (ray_measurable R g hu measurable_snd measurable_fst.snd))).mul
    (h.borel.comp (measurable_snd.prodMk measurable_fst))

theorem raw_eq (M : Coefficient) :
    pack (raw P f g M) =ᵐ[(frequencies P).prod μ] CompactPair.kernel P f g M := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_spectral P)] with z hz
  have hh : (z.2,unit z.1.1,unit z.1.2) ∈ region P := ⟨trivial,hz.1.2,hz.2.2⟩
  rw [pack,raw,onRegion,indicator_of_mem hh,CompactPair.kernel,CompactPair.mass,
    CompactPair.radii,CompactPair.oscillation,pulse,pulse,star_mul,star_div₀]
  simp only [Complex.star_def,Complex.conj_ofReal,div_eq_mul_inv,mul_inv_rev]
  ring

theorem raw_good (h : Admissible P M) : Good dξ dζ μ (raw P f g M) :=
  ⟨measurable_raw P f g h,(CompactPair.absolute P f g h).congr (raw_eq P f g M).symm⟩

theorem left_substitution (h : Admissible P M) :
    Good dν dξ μ (keepLeft P f g M) ∧
      total dξ dζ μ (raw P f g M) = total dν dξ μ (keepLeft P f g M) := by
  have hh := polar R g U true
    (fun z ξ x => pulse L f U x ξ * onRegion P M (x,unit ξ,z))
    (raw_good P f g h).flip (measurable_keepLeft P f g h)
    (fun ζ _ ξ x => by unfold flip raw orient; simp only [if_true]; ring)
    (fun z ξ x => mul_comm ..)
  exact ⟨hh.1,(total_flip dξ dζ μ _).symm.trans hh.2⟩

theorem right_substitution (h : Admissible P M) :
    Good dω dζ μ (keepRight P f g M) ∧
      total dξ dζ μ (raw P f g M) = total dω dζ μ (keepRight P f g M) :=
  polar L f U false
    (fun w ζ x => star (pulse R g U x ζ) * onRegion P M (x,w,unit ζ))
    (raw_good P f g h) (measurable_keepRight P f g h)
    (fun ξ _ ζ x => by unfold raw orient; simp only [Bool.false_eq_true,if_false]; ring)
    (fun w ζ x => mul_comm ..)

theorem both_substitution (h : Admissible P M) :
    Good dω dν μ (angular P f g M) ∧
      total dξ dζ μ (raw P f g M) = total dω dν μ (angular P f g M) := by
  obtain ⟨hl,he⟩ := left_substitution P f g h
  have hh := polar L f U false
    (fun w z x => star (ray R g U x z) * onRegion P M (x,w,z))
    hl.flip (measurable_angular P f g h)
    (fun ξ _ z x => by unfold flip keepLeft orient; simp only [Bool.false_eq_true,if_false]; ring)
    (fun w z x => by unfold angular orient; simp only [Bool.false_eq_true,if_false]; ring)
  exact ⟨hh.1,he.trans ((total_flip dν dξ μ _).symm.trans hh.2)⟩

theorem I_eq (M : Coefficient) :
    CompactPair.I P f g M = (normalization:ℂ)^2 * total dξ dζ μ (raw P f g M) :=
  congrArg ((normalization:ℂ)^2 * ·) (integral_congr_ae (raw_eq P f g M).symm)

end Curvature.Initial.RowRadial
