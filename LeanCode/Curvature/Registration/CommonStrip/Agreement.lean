import Curvature.Registration.CommonStrip.Sizes

/-!
# Agreement of the full normal products from local comparisons

For `st:zp-s030:strip`, a given common time and a fixed positive
common time lie in one closed common prefix. This argument works
unchanged when there is no last time or no finite upper bound.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {D : MaximalData}
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)
variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d' : Development D I' J' g' t' ι' F')

theorem common_agreement_of_restarts
    (ha : d.Admissible) (ha' : d'.Admissible) (h : d.CommonFiniteness d')
    (restart : ∀ (s : J) (s' : J'), s.val = s'.val → ∀ {R : ℝ},
      s.val < R → Ico 0 R ⊆ J.carrier → Ico 0 R ⊆ J'.carrier →
      d.product.metric s.val = d'.product.metric s'.val →
      d.product.second d.space s.val = d'.product.second d'.space s'.val →
      ((d.datum s).P 1 < ⊤ ∨ (d'.datum s').P 1 < ⊤) →
      ∃ δ ∈ Ioo 0 (R-s.val), ∀ r ∈ Icc s.val (s.val+δ), d.sameProductAt d' r) :
    ∀ r ∈ (J.common J').carrier, d.sameProductAt d' r := by
  intro r hr
  obtain ⟨b,hb,hpos⟩ := (J.common J').positive
  have hR : max r b ∈ (J.common J').carrier := by
    rcases le_total r b with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have h₁ : Ico 0 (max r b) ⊆ J.carrier :=
    Ico_subset_Icc_self.trans (J.connected.out J.zero hR.1)
  have h₂ : Ico 0 (max r b) ⊆ J'.carrier :=
    Ico_subset_Icc_self.trans (J'.connected.out J'.zero hR.2)
  refine d.propagate d' hR (hpos.trans_le (le_max_right _ _)) ?_ r
    ⟨(J.common J').nonneg hr,le_max_left _ _⟩
  intro q hq hg hk
  exact restart ⟨q,h₁ hq⟩ ⟨q,h₂ hq⟩ rfl hq.2 h₁ h₂ hg hk (d.common_finite_at d' ha ha' h hR q hq)

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M'] [BorelSpace M'] in
/-- The second forms then agree even at an included terminal time. -/
theorem common_second_of_agreement (h : ∀ r ∈ (J.common J').carrier, d.sameProductAt d' r)
    (r : ℝ) (hr : r ∈ (J.common J').carrier) :
    d.product.second d.space r = d'.product.second d'.space r :=
  d.second_of_prefix d' hr fun s hs =>
    h s ((J.common J').connected.out (J.common J').zero hr hs)

end Curvature.Development
