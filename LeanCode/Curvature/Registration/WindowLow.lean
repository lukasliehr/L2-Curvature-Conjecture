import Curvature.Introduction.Development.PhysicalLow
import Curvature.Introduction.Development.VolumeContinuity
import Curvature.Introduction.Development.ComparisonLeaf

/-!
# Low bounds on an initial clock strip

Step 1 of `st:fd217-1:registration`. The two extrema are taken on
the same compact strip of the prescribed development. The positive
volume minimum is a real number since the unit volume radii are
finite at every attained time.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {U : Set J}

theorem compact_provisional (had : d.Admissible) (hn : U.Nonempty) (hc : IsCompact U) :
    ∃ K v : ℝ, d.Provisional K v U := by
  obtain ⟨hfin, hcurv, _⟩ := d.curvature_continuity had
  obtain ⟨hpos, hrad⟩ := d.volume_continuity had
  obtain ⟨a, _, hmax⟩ := hc.exists_isMaxOn hn hcurv.continuousOn
  obtain ⟨b, _, hmin⟩ := hc.exists_isMinOn hn hrad.continuousOn
  refine ⟨(d.curvatureSize a).toReal, (d.radius b).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_pos (hpos b).1.ne' (hpos b).2.ne, ?_⟩
  intro s hs
  have hu := ENNReal.ofReal_le_ofReal (hmax hs)
  have hl := ENNReal.ofReal_le_ofReal (hmin hs)
  rw [ENNReal.ofReal_toReal (hfin s).ne] at hu
  rw [ENNReal.ofReal_toReal (hpos s).2.ne] at hl
  exact ⟨hu, hl⟩

theorem window_provisional (had : d.Admissible) {a : ℝ} (ha : 0 < a)
    (hj : Icc 0 a ⊆ J.carrier) :
    ∃ K v : ℝ, d.Provisional K v {s : J | s.val ∈ Icc 0 a} := by
  refine d.compact_provisional had ⟨⟨0,J.zero⟩,le_rfl,ha.le⟩ ?_
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' {s : J | s.val ∈ Icc 0 a} = Icc 0 a :=
    Subset.antisymm (image_subset_iff.mpr (fun _ hs => hs))
      (fun r hr => ⟨⟨r,hj hr⟩,hr,rfl⟩)
  rw [he]
  exact isCompact_Icc

theorem window_lapse (had : d.Admissible) (p : M) : lapse I g t p ≤ 1 :=
  d.leafLapse_upper had.initial_end (d.space.time p) ⟨p,rfl⟩

theorem window_low (_hd : d.Smooth) (had : d.Admissible) {a : ℝ} (ha : 0 < a)
    (hj : Icc 0 a ⊆ J.carrier) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ p : M, t p ∈ Icc 0 a → lapse I g t p ≤ 1) ∧
      ∀ s : J, s.val ∈ Icc 0 a → ∀ p, d.logGradientLength s p ≤ A := by
  obtain ⟨K, v, h⟩ := d.window_provisional had ha hj
  exact ⟨Green.LogLapse.lapseCost K h.positive,
    zero_le_one.trans (Green.LogLapse.one_le_lapseCost K h.positive),
    fun p _ => d.window_lapse had p, d.physical_acceleration had.initial_end (.inl had) h⟩

end Curvature.Development
