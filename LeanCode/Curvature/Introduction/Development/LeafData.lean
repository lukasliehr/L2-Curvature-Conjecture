import Curvature.Introduction.Development.LeafData.Size
import Curvature.Introduction.Development.LeafData.Time
import Curvature.Introduction.Development.Shift

/-!
# Translated development based at a full leaf

Lemma 137.55 (`st:classical-assembly:leaf-data`). The first part is
`datum_af` and `datum_P_zero`. For the second, take the identity on the
chosen full leaf as the change of initial data and restrict to the
entire future portion of the original forward interval.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf shiftedClock shiftedCharts shiftedManifold)
open TimeCut (Cut restricted leafCharts leafManifold)
open Time.Forward (suffix suffix_subset suffix_least fromTime)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

private theorem induced_refl {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    (a : BilinearField S Y) : inducedField S S (Diffeomorph.refl S Y ∞) a = a := by
  funext x
  ext u v
  rw [Diffeomorph.coe_refl,inducedField_apply,mfderiv_id]
  rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

/-- The initial embedding is the corestriction of the original
inclusion. The normal product uses the original inverse slice map. -/
theorem restart (ha : d.Admissible) (hd : d.Smooth) (s b : J) (hsb : s < b) :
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
    ∃ (ι' : (d.datum s).M → Cut t K) (G : ℝ × (d.datum s).M → Cut t K)
      (d' : Development (d.datum s) R L (C.metric g) u ι' G),
      d'.Smooth ∧ d'.Admissible ∧
      Temporal.ProductConclusion R (C.metric g) L.toDomain u ⟨0,L.zero⟩ ι' G ∧
      (∀ y : Leaf J.toDomain t s, (ι' y).val = y.val) ∧
      (∀ (τ : L) (y : Leaf J.toDomain t s),
        (G (τ.val,y)).val = F (s.val + τ.val,(d.slice s).symm y)) := by
  let K := suffix s b hsb
  let hK := suffix_subset s b hsb
  let hs := suffix_least s b hsb
  let e := Diffeomorph.refl S (Leaf J.toDomain t s) ∞
  obtain ⟨ι',G,d',hd',hp,hi,hg,_,haa⟩ := d.shift (D' := d.datum s) hd K hK
    (s := s) hs e (induced_refl _) (induced_refl _)
  exact ⟨ι',G,d',hd',haa ha,hp,hi,hg⟩

end Curvature.Development
