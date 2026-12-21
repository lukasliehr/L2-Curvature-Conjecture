import Curvature.DivCurl.LeafRecovery

/-!
# Single hypersurface recovery with a common constant

At order zero the pointwise bound still uses the first-order
recovery. All the quantities in the conclusion are measured on
the same induced maximal datum.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X)
open DivCurl.MaximalVacuum (leafCost leafCost_nonneg)

local notation "o₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "S" => 𝓘(ℝ,X)

def intrinsicCost (W : ℕ → ℝ≥0∞) {v : ℝ} (hv : 0 < v) (q : ℕ) :=
  let m := max 1 q
  1 + 2 * leafCost m (W 0).toReal (∑ i ∈ Finset.range (m+1), W i).toReal hv

theorem intrinsicCost_pos (W : ℕ → ℝ≥0∞) {v : ℝ} (hv : 0 < v) (q : ℕ) :
    0 < intrinsicCost W hv q :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by norm_num)
    (leafCost_nonneg _ ENNReal.toReal_nonneg _ _))

variable {F H M Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [TopologicalSpace Y] [ChartedSpace X M] [ChartedSpace H Y]
    [FiniteDimensional ℝ F] [IsManifold S ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : DivCurl.TimeOrientation J g} (h : DivCurl.MaximalVacuum (E := X) g j T o)
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [mM : MeasurableSpace M] [BorelSpace M]

theorem recover (hc : h.spatial.LengthComplete) (hcut : Nonempty h.spatial.CutoffSequence)
    {v : ℝ} (hv : 0 < v) (hvol : ENNReal.ofReal v ≤ volumeRadius h.spatial 1)
    (hk : h.spatial.tensorLp o₀ 2 univ h.kTensor < ⊤)
    (W : ℕ → ℝ≥0∞) (hf : ∀ j, W j < ⊤) (hw : ∀ j, h.WSize o₀ j 2 ≤ W j) (q : ℕ) :
    (⨆ y, ENNReal.ofReal (h.kLength y)) + (h.inducedData hc).P q ≤
      ENNReal.ofReal (intrinsicCost W hv q) := by
  have he : mM = borel M := BorelSpace.measurable_eq
  subst mM
  letI : MeasurableSpace M := borel M
  obtain ⟨cut⟩ := hcut
  let m := max 1 q
  let B := ∑ i ∈ Finset.range (m+1), W i
  have hB : B < ⊤ := ENNReal.sum_lt_top.mpr fun i _ => hf i
  let A := leafCost m (W 0).toReal B.toReal hv
  have ha : 0 ≤ A := leafCost_nonneg _ ENNReal.toReal_nonneg _ _
  have h₀ : h.WSize o₀ 0 2 ≤ ENNReal.ofReal (W 0).toReal :=
    (hw 0).trans_eq (ENNReal.ofReal_toReal (hf 0).ne).symm
  have h₁ : ∑ i ∈ Finset.range (m+1), h.WSize o₀ i 2 ≤ ENNReal.ofReal B.toReal :=
    (Finset.sum_le_sum (fun i _ => hw i)).trans_eq (ENNReal.ofReal_toReal hB.ne).symm
  obtain ⟨hP,hk'⟩ := h.leaf_recovery ENNReal.toReal_nonneg ENNReal.toReal_nonneg hv
    hc cut hvol hk h₀ h₁
  have hs : (⨆ y, ENNReal.ofReal (h.kLength y)) ≤ ENNReal.ofReal A :=
    iSup_le fun y => ENNReal.ofReal_le_ofReal (hk' (le_max_left _ _) y)
  have ht : (h.inducedData hc).P q ≤ ENNReal.ofReal A :=
    ((h.inducedData hc).P_mono (le_max_right 1 q)).trans hP
  refine (add_le_add hs ht).trans ?_
  rw [← ENNReal.ofReal_add ha ha]
  exact ENNReal.ofReal_le_ofReal (show A + A ≤ 1 + 2*A by linarith)

end Curvature.Graph.Intrinsic
