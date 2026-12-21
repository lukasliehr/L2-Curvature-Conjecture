import Curvature.Registration.WaveHit.Transfer
import Curvature.Registration.WaveHit.Hit

/-!
# Matching two normal segments in one wave chart

Lemma 138.2 (`st:fd217-1:wave-hit`). Use the reversed wave charts
of the two actual prefix cuts, the same coordinate model and the same
cap chart. The resulting comparison has source and target open in the
original developments. The hypothesis on the lapse integral uses only
the source line. The proof only needs the intervals to contain [0,b].
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit

open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold)
local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M']
    {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I' J' g' t' ι' F')
    {a b s : ℝ} {G : Scalar.Target → Chart.Form Scalar.Target}
    {χ : OpenPartialHomeomorph D.M X} {x : D.M}

theorem wave_hit (hb : 0 < b) (hb₁ : b ≤ 1) (hj : Icc 0 b ⊆ J.carrier)
    (hj' : Icc 0 b ⊆ J'.carrier) (hG : Model G a)
    (hp : prefixGraphs d hb hj G a χ) (hq : prefixGraphs d' hb hj' G a χ)
    (hl : ∀ p, t p ∈ Icc 0 b → lapse I g t p ≤ 1)
    (hl' : ∀ q, t' q ∈ Icc 0 b → lapse I' g' t' q ≤ 1)
    (hx : x ∈ χ.source) (h₀ : χ x = 0) (hs : s ∈ Ioo 0 b)
    (hi : 4*s < ∫ v in Icc (0:ℝ) b, lapse I g t (F (v,x))) :
    Hit I I' g g' t t' ι ι' F F' b b s x := by
  let K := Time.Domain.closedInterval hb
  let C := TimeCut.restrict d.space (K := K) hj
  let C' := TimeCut.restrict d'.space (K := K) hj'
  letI := C.charts
  letI := C'.charts
  letI := C.manifold
  letI := C'.manifold
  obtain ⟨P⟩ := prefix_patch d hb hb₁ hj hG hp hl
  obtain ⟨Q⟩ := prefix_patch d' hb hb₁ hj' hG hq hl'
  exact transfer d d' hb hj hj' hs
    (P.hit Q hs hx h₀ (hi.trans_eq (prefix_integral d hb hj x).symm))

end Curvature.Registration.WaveHit
