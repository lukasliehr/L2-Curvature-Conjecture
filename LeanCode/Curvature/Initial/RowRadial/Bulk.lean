import Curvature.Initial.RowRadial.Kernels

/-!
# Cartesian and radial representations for each orientation

Retain the Cartesian integral on the side carrying the
multiplier. The other angle is outermost. In a trace term
both angles precede the spatial integral. No spatial cutoff
or extra Fourier normalization is inserted.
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


theorem left_at {z : Sphere} (hz : z ∈ (R).cap) (M : Coefficient) :
    (∫ x, ∫ ξ, keepLeft P f g M z ξ x ∂dξ ∂μ) = left P f g M z := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_mem (L).spectral_borel).mono fun ξ hξ => ?_)
  dsimp only
  rw [keepLeft,onRegion,indicator_of_mem
    (show (x,unit ξ,z) ∈ region P from ⟨trivial,hξ.2,hz⟩)]

theorem right_at {w : Sphere} (hw : w ∈ (L).cap) (M : Coefficient) :
    (∫ x, ∫ ζ, keepRight P f g M w ζ x ∂dζ ∂μ) = right P f g M w := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_mem (R).spectral_borel).mono fun ζ hζ => ?_)
  dsimp only
  rw [keepRight,onRegion,indicator_of_mem
    (show (x,w,unit ζ) ∈ region P from ⟨trivial,hw,hζ.2⟩)]

theorem both_at {w z : Sphere} (hw : w ∈ (L).cap) (hz : z ∈ (R).cap) (M : Coefficient) :
    (∫ x, angular P f g M w z x ∂μ) = both P f g M w z := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  rw [angular,onRegion,indicator_of_mem (show (x,w,z) ∈ region P from ⟨trivial,hw,hz⟩)]

variable (h : Admissible P M)
include h

theorem left_integrable : IntegrableOn (left P f g M) (R).cap σ :=
  (left_substitution P f g h).1.outer_rev.1.congr
    ((ae_restrict_mem (P.caps.cap_borel _)).mono fun _ hz => left_at P f g hz M)

theorem right_integrable : IntegrableOn (right P f g M) (L).cap σ :=
  (right_substitution P f g h).1.outer_rev.1.congr
    ((ae_restrict_mem (P.caps.cap_borel _)).mono fun _ hw => right_at P f g hw M)

theorem left_eq :
    CompactPair.I P f g M = (normalization : ℂ)^2 * ∫ z in (R).cap, left P f g M z ∂σ := by
  obtain ⟨hk,he⟩ := left_substitution P f g h
  rw [I_eq,he,hk.outer_rev.2]
  exact congrArg ((normalization : ℂ)^2 * ·) (integral_congr_ae
    ((ae_restrict_mem (P.caps.cap_borel _)).mono fun _ hz => left_at P f g hz M))

theorem right_eq :
    CompactPair.I P f g M = (normalization : ℂ)^2 * ∫ w in (L).cap, right P f g M w ∂σ := by
  obtain ⟨hk,he⟩ := right_substitution P f g h
  rw [I_eq,he,hk.outer_rev.2]
  exact congrArg ((normalization : ℂ)^2 * ·) (integral_congr_ae
    ((ae_restrict_mem (P.caps.cap_borel _)).mono fun _ hw => right_at P f g hw M))

theorem both_integrable :
    Integrable (fun p : Sphere × Sphere => both P f g M p.1 p.2) ((dω).prod dν) := by
  refine (both_substitution P f g h).1.absolute.integral_prod_left.congr ?_
  rw [Measure.prod_restrict]
  exact (ae_restrict_mem ((P.caps.cap_borel _).prod (P.caps.cap_borel _))).mono fun _ hp =>
    both_at P f g hp.1 hp.2 M

theorem both_eq :
    CompactPair.I P f g M = (normalization : ℂ)^2 *
      ∫ w in (L).cap, ∫ z in (R).cap, both P f g M w z ∂σ ∂σ := by
  obtain ⟨hk,he⟩ := both_substitution P f g h
  rw [I_eq,he,hk.outer.2]
  refine congrArg ((normalization : ℂ)^2 * ·)
    (integral_congr_ae ((ae_restrict_mem (P.caps.cap_borel _)).mono fun _ hw => ?_))
  exact integral_congr_ae ((ae_restrict_mem (P.caps.cap_borel _)).mono
    fun _ hz => both_at P f g hw hz M)

omit h in
private theorem measurable_outer {K : Sphere → Space → Space → ℂ}
    (hm : Measurable (pack K)) (ρ : Measure Space) [SFinite ρ] :
    Measurable (fun z => ∫ x, ∫ ξ, K z ξ x ∂ρ ∂μ) := by
  have ht : Measurable (fun y : (Sphere × Space) × Space => K y.1.1 y.2 y.1.2) :=
    hm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  exact ((ht.stronglyMeasurable.integral_prod_right' (ν := ρ)).integral_prod_right' (ν := μ)).measurable

omit h in
private theorem measurable_on {F G : Sphere → ℂ} {s : Set Sphere}
    (hf : Measurable F) (hs : MeasurableSet s) (he : EqOn F G s) : Measurable (s.indicator G) := by
  have heq : s.indicator G = s.indicator F := by
    funext w
    by_cases hw : w ∈ s
    · rw [indicator_of_mem hw,indicator_of_mem hw,he hw]
    rw [indicator_of_notMem hw,indicator_of_notMem hw]
  rw [heq]
  exact hf.indicator hs

theorem left_measurable : Measurable ((R).cap.indicator (left P f g M)) := by
  have he := measurable_outer P (measurable_keepLeft P f g h) dξ
  exact measurable_on he (P.caps.cap_borel _) fun _ hz => left_at P f g hz M

theorem right_measurable : Measurable ((L).cap.indicator (right P f g M)) := by
  have he := measurable_outer P (measurable_keepRight P f g h) dζ
  exact measurable_on he (P.caps.cap_borel _) fun _ hw => right_at P f g hw M

end Curvature.Initial.RowRadial
