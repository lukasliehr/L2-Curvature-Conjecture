import Curvature.Introduction.Propagation.Local.Cover
import Curvature.Introduction.Propagation.Integrals

/-!
# Combining the end and the compact core

Lemma 1.27 (`st:fe001-1:local`), Step 4. The estimate is made in
the original Borel label volume. All higher-order sizes remain
extended quantities until the final finite-sum bound.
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

theorem finite_from_tail {K : Set D.M} (hK : IsCompact K) {V : Set J} (hV : IsCompact V)
    {m : ℕ} {B : ℕ → ℝ≥0∞} (hb : ∀ j ≤ m, B j < ⊤)
    (ht : ∀ s ∈ V, ∀ j ≤ m, d.observerIntegral s j Kᶜ ≤ B j) :
    (⨆ s ∈ V, d.H s m) < ⊤ := by
  obtain ⟨A,hA,hcore⟩ := d.observerIntegral_compact m hK hV
  let L := ∑ j ∈ Finset.range (m+1), (A+B j)^(1/2:ℝ)
  have hl : L < ⊤ := ENNReal.sum_lt_top.mpr fun j hj =>
    ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.add_lt_top.mpr ⟨hA,hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩).ne
  refine lt_of_le_of_lt (iSup_le fun s => iSup_le fun hs => ?_) hl
  change d.space.H s m ≤ L
  rw [Temporal.Space.H]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : d.space.observerSize s j ^ 2 ≤ A+B j := by
    refine le_trans ?_ (add_le_add (hcore s hs j hj') (ht s hs j hj'))
    rw [← d.observerIntegral_univ,d.observerIntegral_label,d.observerIntegral_label,
      d.observerIntegral_label,← union_compl_self K]
    exact lintegral_union_le _ _ _
  have hh := ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ) ≤ 1/2)
  rw [one_div]
  rwa [← ENNReal.rpow_two,one_div,ENNReal.rpow_rpow_inv two_ne_zero] at hh

end Curvature.Development
