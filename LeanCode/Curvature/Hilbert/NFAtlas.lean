import Curvature.Hilbert.NFAtlas.Arrays
import Curvature.Hilbert.NFAtlas.Transfer

/-!
# Spatial derivatives in the original normal charts

Lemma 6.36 (`st:hilbert-b:nf-atlas`). Round the common bound up
to a natural number and add the finitely many absolute estimates
through this integer. This makes the resulting bound nondecreasing
in every real input without changing the order of the required
initial or intrinsic norms.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)

def budget (N q : ℕ) (W B : ℝ) :=
  count N q (Fintype.card (Fin 3) * (Fintype.card (Fin 3 × Fin 3) * gSize q W B)) +
  count N q (Fintype.card (Fin 3 × Fin 3) * kSize q W B) +
  count N q (Fintype.card (Fin 3) * nSize q W B)

def rounded (N q : ℕ) (W : ℝ) :=
  ∑ j ∈ Finset.range (⌈W⌉₊+1), |budget N q j (Transfer.cost q j (Transfer.bound q j))|

theorem rounded_nonneg (N q : ℕ) (W : ℝ) : 0 ≤ rounded N q W :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem rounded_mono (N q : ℕ) : Monotone (rounded N q) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ (Nat.ceil_mono h))) (fun _ _ _ => abs_nonneg _)

def cost (N q : ℕ) (c S₀ d K Q G : ℝ) :=
  rounded N q (max 1 (max c (max S₀ (max d (max K (max Q G))))))

theorem cost_mono {c S₀ d K Q G c' S₀' d' K' Q' G' : ℝ}
    (N q : ℕ) (hc : c ≤ c') (hs : S₀ ≤ S₀') (hd : d ≤ d') (hk : K ≤ K')
    (hq : Q ≤ Q') (hg : G ≤ G') :
    cost N q c S₀ d K Q G ≤ cost N q c' S₀' d' K' Q' G' :=
  rounded_mono N q (max_le_max le_rfl (max_le_max hc
    (max_le_max hs (max_le_max hd (max_le_max hk (max_le_max hq hg))))))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0) {q : ℕ} {W B : ℝ}

theorem estimate (h : F.Limited q W) (hB : 1 ≤ B) (hi : Inputs F q B)
    (t : ℝ) (ht : t ∈ Icc 0 d) :
    (InH q (A.first (F.g t)) ∧ InH q (A.form (F.k t)) ∧ InH q (A.df (F.n t))) ∧
    F.size q t ≤ ENNReal.ofReal (budget N q W B) := by
  have h₁ := mul_nonneg (Nat.cast_nonneg (Fintype.card (Fin 3)))
    (mul_nonneg (Nat.cast_nonneg (Fintype.card (Fin 3 × Fin 3))) (gSize_nonneg q h.one hB))
  have h₂ := mul_nonneg (Nat.cast_nonneg (Fintype.card (Fin 3 × Fin 3))) (kSize_nonneg q W hB)
  have h₃ := mul_nonneg (Nat.cast_nonneg (Fintype.card (Fin 3))) (nSize_nonneg q W hB)
  obtain ⟨hg,eg⟩ := chart_bound (q := q) _ (first_smooth F t ht) h₁
    (fun i β => dg_array F t ht i h hB hi (Weighted.mem_indices.mp β.property))
  obtain ⟨hk,ek⟩ := chart_bound (q := q) _ (kArray_smooth F t ht) h₂
    (fun i β => k_array F t ht i h hB hi (Weighted.mem_indices.mp β.property))
  obtain ⟨hn,en⟩ := chart_bound (q := q) _ (dn_smooth F t ht) h₃
    (fun i β => dn_array F t ht i h hB hi (Weighted.mem_indices.mp β.property))
  refine ⟨⟨hg,hk,hn⟩,?_⟩
  rw [budget,ENNReal.ofReal_add (add_nonneg (count_nonneg _ _ h₁) (count_nonneg _ _ h₂))
    (count_nonneg _ _ h₃),ENNReal.ofReal_add (count_nonneg _ _ h₁) (count_nonneg _ _ h₂)]
  exact add_le_add (add_le_add eg ek) en

theorem uniform (h : F.Limited q W) :
    (∀ t ∈ Icc 0 d, InH q (A.first (F.g t)) ∧ InH q (A.form (F.k t)) ∧ InH q (A.df (F.n t))) ∧
    (⨆ t : Icc 0 d, F.size q t.val) ≤ ENNReal.ofReal (rounded N q W) := by
  have hc := h.mono (Nat.le_ceil W)
  have he := estimate F hc (Transfer.cost_ge q hc.one) (Transfer.apply hc)
  refine ⟨fun t ht => (he t ht).1,iSup_le fun t =>
    (he _ t.property).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j : ℕ =>
    |budget N q j (Transfer.cost q j (Transfer.bound q j))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self ⌈W⌉₊)))

end NFAtlas

namespace Family
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)

theorem nf_atlas (q : ℕ) :
    (∀ t ∈ Icc 0 d, InH q (A.first (F.g t)) ∧ InH q (A.form (F.k t)) ∧ InH q (A.df (F.n t))) ∧
    (⨆ t : Icc 0 d, F.size q t.val) ≤ ENNReal.ofReal
      (NFAtlas.cost N q F.c F.S₀ d F.K (F.Q (q+3)) (hSize (q+2) (A.first (F.g 0))).toReal) := by
  unfold NFAtlas.cost
  apply NFAtlas.uniform
  constructor <;> repeat' first | exact le_rfl | exact le_max_left _ _ | exact le_max_right _ _ | apply le_max_of_le_right

end Family
end Curvature.ClassicalLapse
