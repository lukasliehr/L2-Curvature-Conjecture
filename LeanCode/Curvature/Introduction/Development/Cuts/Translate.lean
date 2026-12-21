import Curvature.Introduction.Development.Cuts.Prefix
import Curvature.Introduction.Development.LeafData.Time

/-!
# The time and tensor identifications on a translated cut

For `st:fe001-1:cuts`, identify the whole retained interval first.
This includes the closed time segment between the restart time and
any later member of the original interval. No cap at a missing time
is involved.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature

open Harmonic (X)
open Temporal (Leaf shiftedClock shiftedCharts shiftedManifold)
open TimeCut (Cut restricted leafCharts leafManifold)

namespace Time.Forward

variable {J : Forward} (s b : J) (hsb : s < b)

theorem fromTime_segment : Icc 0 (b.val - s.val) ⊆ (fromTime s b hsb).carrier := by
  intro τ hτ
  obtain ⟨hl,hu⟩ := hτ
  have hh : s.val ≤ s.val + τ := le_add_of_nonneg_right hl
  exact (mem_fromTime s b hsb).mpr
    ⟨J.connected.out s.property b.property ⟨hh,by linarith⟩,hh⟩

def originalTime (τ : fromTime s b hsb) : J :=
  ⟨s.val + τ.val, ((mem_fromTime s b hsb).mp τ.property).1⟩

theorem originalTime_val (τ : fromTime s b hsb) :
    (originalTime s b hsb τ).val = s.val + τ.val := rfl

end Time.Forward

namespace Development
open Time.Forward (suffix suffix_subset suffix_least fromTime originalTime)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

/-- The observer sums and volume radii use only the ambient metric,
clock and full leaf. The restarted labels can be arbitrary. -/
theorem translated_sizes (s b : J) (hsb : s < b) :
    let K := suffix s b hsb
    let hK := suffix_subset s b hsb
    let hs := suffix_least s b hsb
    let C := TimeCut.restrict d.space (K := K) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
    letI := shiftedCharts (t := restricted t K) hs
    letI := shiftedManifold (t := restricted t K) hs
    let u := shiftedClock (restricted t K) s.val
    let L := fromTime s b hsb
    ∀ {D' : MaximalData} {ι' : D'.M → Cut t K} {G : ℝ × D'.M → Cut t K}
      (d' : Development D' R L (C.metric g) u ι' G) (τ : L),
      (∀ m, d'.H τ m = d.H (originalTime s b hsb τ) m) ∧
      d'.radius τ = d.radius (originalTime s b hsb τ) := by
  intro K hK hs C u L D' ι' G d' τ
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
  letI := shiftedCharts (t := restricted t K) hs
  letI := shiftedManifold (t := restricted t K) hs
  let B := C.temporalSpace d.space hK
  let T := (C.cutMap d.space d.product hK).trans (B.shiftMap hs)
  exact ⟨fun m => (B.H_shift hs τ m).trans
    (C.H_eq d.space hK (K.oldTime hs τ) m),T.radius τ 1⟩

end Development
end Curvature
