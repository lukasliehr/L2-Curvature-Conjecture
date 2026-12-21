import Curvature.Introduction.Propagation.Local
import Curvature.Introduction.Development.LeafEstimates

/-!
# Restart at a single bounded interior time

For `st:fe001-1:propagation`, use the recovery estimate on the one
leaf where the ambient order is known finite. Apply the local
lemma in the restarted labels, then transport its bound back through
the translated cut. No uniform restart width is assumed.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
open Temporal (Leaf)
open Propagation
local notation "S" => 𝓘(ℝ,X)
universe u v w z

variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

open TimeCut (Cut restricted leafCharts leafManifold)
open Time.Forward (suffix suffix_subset suffix_least fromTime originalTime fromTime_segment)
open Temporal (shiftedClock shiftedCharts shiftedManifold)

theorem restart_finite (hd : d.Smooth) (ha : d.Admissible)
    {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hc : 1 ≤ C)
    (hlow : ∀ s : J, d.H s 0 ≤ ENNReal.ofReal C ∧ ENNReal.ofReal C⁻¹ ≤ d.radius s)
    (s b : J) (hsb : s < b) (hs : d.H s m < ⊤) :
    ∃ r ∈ Ioc (0:ℝ) (b.val-s.val),
      (⨆ u : J, ⨆ _ : u.val ∈ Icc s.val (s.val+r), d.H u m) < ⊤ := by
  have hv := inv_pos.mpr (zero_lt_one.trans_le hc)
  have he : d.H s m ≤ ENNReal.ofReal (d.H s m).toReal := (ENNReal.ofReal_toReal hs.ne).ge
  have hf : (d.datum s).P m < ⊤ :=
    (d.recovery_at ha (zero_le_one.trans hc) ENNReal.toReal_nonneg hv s
      (hlow s).1 (hlow s).2 he).1.trans_lt ENNReal.ofReal_lt_top
  let K := suffix s b hsb
  let hK := suffix_subset s b hsb
  let h₀ := suffix_least s b hsb
  let T := TimeCut.restrict d.space (K := K) hK
  letI := T.charts
  letI := T.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
  letI := shiftedCharts (t := restricted t K) h₀
  letI := shiftedManifold (t := restricted t K) h₀
  let U := fromTime s b hsb
  obtain ⟨hu,ι',G,d',hd',ha',_,_,_,hh⟩ := d.translated_cut hd ha s b hsb
  have hp : 0 < b.val - s.val := sub_pos.mpr hsb
  let a : U := ⟨_,hu (right_mem_Icc.mpr hp.le)⟩
  have hl (τ : U) (_ : τ ≤ a) :
      d'.H τ 0 ≤ ENNReal.ofReal C ∧ ENNReal.ofReal C⁻¹ ≤ d'.radius τ := by
    rw [(hh τ).1,(hh τ).2]
    exact hlow _
  obtain ⟨r,hr,hf'⟩ := d'.local_observer_finite hd' ha' (d.datum_af ha s)
    hm hf (b := a) hp hc hl
  refine ⟨r,hr,lt_of_le_of_lt (iSup_le fun u => iSup_le fun hx => ?_) hf'⟩
  have hm' : u.val - s.val ∈ Icc 0 r :=
    ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩
  let τ : U := ⟨_,hu ⟨hm'.1,hm'.2.trans hr.2⟩⟩
  have hx' : originalTime s b hsb τ = u :=
    Subtype.ext (add_sub_cancel _ _)
  have h := (hh τ).1 m
  rw [hx'] at h
  exact h.symm.trans_le (le_iSup_of_le τ (le_iSup_of_le hm' le_rfl))

end Curvature.Development
