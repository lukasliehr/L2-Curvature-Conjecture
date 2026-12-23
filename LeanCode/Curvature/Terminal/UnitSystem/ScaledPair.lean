import Curvature.LowReference.CapSizes
import Curvature.Registration.SignedReference
import Curvature.Terminal.PreparedDatum.Fields
import Curvature.Terminal.UnitSystem.Extension

/-!
# Weighted sizes of the scaled extension

For `st:fd190-3:initial`. The joined pair `z = (G,K)` of a reference
datum has finite weighted sizes at every order. The scaled pair
`z♯(x) = (G(4x),4K(4x))` lies between `e/2` and `2e`, and its Cartesian
sizes with the weight `(1+|x|²)^{1/2}` are at most `4^{j+1/2}` times those
of `z`.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open Extension.Classical (Choices Setup ReferenceData Sym Matrix3 matrixField eSym entries entries_e
  multiNorm)
open Extension.DatumNorms (extensionSize referenceSize datumSize euclidean sizes_eq datum_norms)
open LowReference.CapSizes (scaledMetric scaledSecond scaled_sizes)
open Registration (joined Sharp.metric Sharp.second Sharp.forwardSecond)
open Weighted (weightedNorm classical_localSobolev)

variable {c : Choices} {S : Setup c} (D : ReferenceData S)

theorem joined_smooth : ContDiff ℝ ∞ (matrixField D.g) ∧ ContDiff ℝ ∞ (matrixField D.k) :=
  ⟨inclusion.contDiff.comp D.fields.g_smooth,inclusion.contDiff.comp D.fields.k_smooth⟩

theorem joined_difference :
    matrixField (fun x => D.g x - eSym) = fun x => matrixField D.g x - euclidean := by
  funext x
  change entries ((D.g x).val - eSym.val) = entries (D.g x).val - 1
  rw [map_sub]
  exact congrArg (entries (D.g x).val - ·) entries_e

/-- Both weighted sums of the matrix fields are the sums of the joined pair. -/
theorem datum_sizes (j : ℕ) :
    datumSize extensionSize (matrixField D.g) (matrixField D.k) j =
        multiNorm ⊤ (j+2) (-1/2) (fun x => D.g x - eSym) + multiNorm ⊤ (j+1) (-3/2) D.k ∧
      datumSize referenceSize (matrixField D.g) (matrixField D.k) j =
        weightedNorm ⊤ (j+2) (-1/2) (fun x => D.g x - eSym) +
          weightedNorm ⊤ (j+1) (-3/2) D.k := by
  obtain ⟨hg,hk⟩ := joined_smooth D
  have h₁ : ContDiff ℝ ∞ (fun x => D.g x - eSym) := D.fields.g_smooth.sub contDiff_const
  have hs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : ContDiff ℝ ∞ f)
      (s : ℕ) : Weighted.LocalSobolev ⊤ s f :=
    classical_localSobolev (hf.of_le (by exact_mod_cast (le_top : (s : ℕ∞) ≤ ⊤))).contDiffOn
  have e₁ := weighted_matrix (hs h₁ (j+2)) (-1/2)
  have e₂ := weighted_matrix (hs D.fields.k_smooth (j+1)) (-3/2)
  rw [joined_difference D] at e₁
  have f₁ := sizes_eq (hg.sub (contDiff_const (c := euclidean))) (j+2) (-1/2)
  have f₂ := sizes_eq hk (j+1) (-3/2)
  exact ⟨congrArg₂ (· + ·) (f₁.2.1.trans e₁.1.symm) (f₂.2.1.trans e₂.1.symm),
    congrArg₂ (· + ·) (f₁.2.2.trans e₁.2.symm) (f₂.2.2.trans e₂.2.symm)⟩

/-- The size `d_e` is the size of the joined pair in `st:fm188-1:signed-reference`. -/
theorem joined_size :
    datumSize extensionSize (matrixField D.g) (matrixField D.k) 0 = (joined D).size :=
  (datum_sizes D 0).1

theorem datum_finite (j : ℕ) :
    datumSize referenceSize (matrixField D.g) (matrixField D.k) j < ⊤ := by
  obtain ⟨hg,hk⟩ := joined_smooth D
  refine (datum_norms hg hk j).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [(datum_sizes D j).1]
  exact (D.conclusion.2.2.1 (j+2) (by omega)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (D.input.D_finite _))

/-- The scaled metric lies between `e/2` and `2e`. -/
theorem scaled_comparable : MetricWeights.Comparable (Sharp.metric D) 2 := by
  intro x v
  obtain ⟨hl,hu⟩ := D.bounds ((4:ℝ) • x) v
  exact ⟨(by norm_num : (2:ℝ)⁻¹ = 1/2) ▸ hl,hu.trans (by nlinarith [sq_nonneg ‖v‖])⟩

theorem scaled_components :
    components (Sharp.metric D) = scaledMetric (matrixField D.g) ∧
      components (Sharp.second D) = scaledSecond 1 (matrixField D.k) := by
  constructor
  · funext x
    exact congrFun (PreparedInput.components_metricField D.g) ((4:ℝ) • x)
  · funext x
    have h := congrFun (PreparedInput.components_metricField D.k) ((4:ℝ) • x)
    rw [scaledSecond,mul_one,← h]
    rfl

/-- The coordinate sizes of the intrinsic budget for the scaled pair. -/
theorem scaled_size (j : ℕ) :
    Budget.coordinateSize (Sharp.metric D) (Sharp.second D) j ≤
      ENNReal.ofReal (4 ^ ((j:ℝ)+1/2)) *
        datumSize referenceSize (matrixField D.g) (matrixField D.k) j := by
  obtain ⟨hg,hk⟩ := joined_smooth D
  have hs : ContDiff ℝ ∞ fun x : X => (4:ℝ) • x := contDiff_const_smul _
  have hg' : ContDiff ℝ ∞ (scaledMetric (matrixField D.g)) := hg.comp hs
  have hk' : ContDiff ℝ ∞ (scaledSecond 1 (matrixField D.k)) :=
    (hk.comp hs).const_smul ((4:ℝ) * 1)
  refine le_of_eq_of_le ?_ (scaled_sizes hg hk (q := 1) abs_one j).2
  rw [Budget.coordinateSize,(scaled_components D).1,(scaled_components D).2]
  exact (congrArg₂ (· + ·) (sizes_eq (hg'.sub (contDiff_const (c := euclidean))) _ _).2.2
    (sizes_eq hk' _ _).2.2).symm

end Curvature.Terminal.UnitSystem
