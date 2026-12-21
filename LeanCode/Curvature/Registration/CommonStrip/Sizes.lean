import Curvature.Registration.CommonStrip.Propagation
import Curvature.Introduction.Development.LeafEstimates
import Curvature.Introduction.Development.VolumeContinuity

/-!
# Pointwise alternatives at a common restart

For `st:zp-s030:strip`, a finite first observer sum on the chosen
original leaf suffices. Apply intrinsic recovery at that single time.
Neither the finite order nor the choice of development is made
uniform on the prefix.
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

/-- Finite observer size implies finite intrinsic size on this same
leaf. The real bounds may vanish and can depend on the time. -/
theorem finite_intrinsic_of_observer (ha : d.Admissible) (s : J) {m : ℕ}
    (hH : d.H s m < ⊤) : (d.datum s).P m < ⊤ := by
  obtain ⟨hv,hv'⟩ := (d.volume_continuity ha).1 s
  have hp := ENNReal.toReal_pos hv.ne' hv'.ne
  have h₀ : d.H s 0 ≤ d.H s m := d.space.H_mono s (Nat.zero_le _)
  have he := ENNReal.ofReal_toReal hH.ne
  exact (d.recovery_at ha ENNReal.toReal_nonneg ENNReal.toReal_nonneg hp s
    (h₀.trans he.symm.le) (ENNReal.ofReal_toReal hv'.ne).le he.symm.le).1.trans_lt
      ENNReal.ofReal_lt_top

def firstOrderAt (s : J) : Prop := (d.datum s).P 1 < ⊤ ∨ d.H s 1 < ⊤

theorem firstOrderAt.intrinsic {d : Development D I J g t ι F} {s : J}
    (h : d.firstOrderAt s) (ha : d.Admissible) : (d.datum s).P 1 < ⊤ :=
  h.elim id (d.finite_intrinsic_of_observer ha s)

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d' : Development D I' J' g' t' ι' F')

/-- At each time with a later common time, one side supplies one
of the two finiteness tests. No test is imposed at a terminal face. -/
def CommonFiniteness : Prop :=
  ∀ r (hr : r ∈ (J.common J').carrier), (∃ R ∈ (J.common J').carrier, r < R) →
    d.firstOrderAt ⟨r,hr.1⟩ ∨ d'.firstOrderAt ⟨r,hr.2⟩

theorem common_finite_at (ha : d.Admissible) (ha' : d'.Admissible)
    (h : d.CommonFiniteness d') {R : ℝ} (hR : R ∈ (J.common J').carrier)
    (s : ℝ) (hs : s ∈ Ico 0 R) :
    let hr := (J.common J').connected.out (J.common J').zero hR (Ico_subset_Icc_self hs)
    (d.datum ⟨s,hr.1⟩).P 1 < ⊤ ∨ (d'.datum ⟨s,hr.2⟩).P 1 < ⊤ := by
  intro hr
  exact (h s hr ⟨R,hR,hs.2⟩).imp (fun h => h.intrinsic ha) (fun h => h.intrinsic ha')

end Curvature.Development
