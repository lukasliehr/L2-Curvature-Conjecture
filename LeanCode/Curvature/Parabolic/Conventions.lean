import Curvature.Parabolic.Fourier.Constants
import Curvature.Parabolic.Conventions.Product
import Mathlib.Data.Nat.Choose.Sum

/-!
# Plane derivative suprema and the fourth-order algebra constant

Items (i) and (ii) of `st:parabolic:conventions`. Enumerate the
two-dimensional multi-indices by degree and first multiplicity.
The resulting constants are uniform in the Euclidean array.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Domain L2Class Hs MultiIndex coordinateDirections directional weight Complexified)
variable {d : ℕ} {s t : ℝ} {E : Type*} [NormedAddCommGroup E]
open Sobolev (indices embeddingConstant)

theorem index_count (j : ℕ) : (indices 2 j).card = (j+2).choose 2 := by
  let T := (Finset.range (j+1)).sigma fun i => Finset.range (i+1)
  have he : T.card = (j+2).choose 2 := by
    simpa [T,Finset.card_sigma] using Nat.sum_range_add_choose j 1
  rw [← he]
  exact Finset.card_bij (fun α _ => ⟨α 0 + α 1,α 0⟩) (by
    intro α hα
    simp only [Sobolev.mem_indices,Fin.sum_univ_two] at hα
    simp only [T,Finset.mem_sigma,Finset.mem_range]
    omega) (by
    intro α _ β _ h
    have h₁ : α 0 + α 1 = β 0 + β 1 := congrArg Sigma.fst h
    have h₂ : α 0 = β 0 := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
    funext i
    fin_cases i <;> simp <;> omega) (by
    rintro ⟨a,b⟩ hp
    simp only [T,Finset.mem_sigma,Finset.mem_range] at hp
    refine ⟨![b,a-b],?_,?_⟩
    · simp [Fin.sum_univ_two]
      omega
    · simp [Nat.add_sub_of_le (show b ≤ a by omega)])

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem CS_sup (f : Hs.realSpace 2 2 E) :
    (⨆ x, ‖Hs.realRepresentative f x‖) ≤ CS * ‖f‖ := ciSup_le (CS_bound f)

def partialSup (k : ℕ) (f : Hs.realSpace s 2 E) :=
  ∑ α ∈ indices 2 k, ⨆ x, ‖directional (coordinateDirections α) (Hs.realRepresentative f) x‖

theorem partialSup_bound {k : ℕ} (hk : (k:ℝ)+2 ≤ s) (f : Hs.realSpace s 2 E) :
    partialSup k f ≤ CEm (k+2) * ‖f‖ := by
  have hh : (embeddingConstant 2 (s-k)).toReal ≤ CS := by
    refine le_trans ?_ (le_max_right _ _)
    exact ENNReal.toReal_mono ((Sobolev.embeddingConstant_lt_top_iff 2 2).mpr
      (by norm_num)).ne (Sobolev.embeddingConstant_antitone _ (by linarith))
  refine le_trans (b := ∑ _α ∈ indices 2 k, CS * ‖f‖) (Finset.sum_le_sum ?_) ?_
  · intro α hα
    apply ciSup_le
    intro x
    obtain ⟨he,hb⟩ := Hs.real_partial_bound (k := k) (by norm_num; linarith) f
      (Sobolev.mem_indices.mp hα) x
    exact he.trans (hb.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
  · rw [Finset.sum_const,nsmul_eq_mul,index_count,CEm,mul_assoc]

theorem CEm_bound {m : ℕ} (hm : 3 ≤ m) (f : Hs.realSpace (m:ℝ) 2 E) :
    partialSup (m-2) f ≤ CEm m * ‖f‖ := by
  have he : m - 2 + 2 = m := by omega
  have hh := partialSup_bound (k := m-2) (by exact_mod_cast he.le) f
  rwa [he] at hh

theorem CE_four (f : Hs.realSpace 4 2 E) : partialSup 2 f ≤ CE * ‖f‖ :=
  (partialSup_bound (by norm_num : ((2:ℕ):ℝ)+2 ≤ 4) f).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

theorem CE_five (f : Hs.realSpace 5 2 E) : partialSup 3 f ≤ CE * ‖f‖ :=
  (partialSup_bound (by norm_num : ((3:ℕ):ℝ)+2 ≤ 5) f).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Curvature.Parabolic
