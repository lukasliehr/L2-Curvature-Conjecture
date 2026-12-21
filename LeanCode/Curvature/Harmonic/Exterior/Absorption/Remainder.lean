import Curvature.Harmonic.Exterior.Absorption.First

/-!
# Terms with derivatives on either cutoff

For `st:a3-harmonic-order:coordinates`, each of the nine ordered
entries contains two first-order terms and one zeroth-order term.
Their L² bounds use only the preceding induction orders.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open RicciCoordinates (Mat part)
open Sobolev Extension.Ball.Density
open Weighted (exterior vol)

variable {r N B D : ℝ} {θ W F : X → ℝ} {a : X → Mat 3}

namespace Cutoff

def remainder (θ W : X → ℝ) (x : X) := D₂ (θ * W) x - θ x • D₂ W x

variable (h : Cutoff r θ) (hw : ContDiffOn ℝ ∞ W (exterior (r+1)))

include h

theorem outside {x : X} (hx : x ∉ (exterior (r+1) : Set X)) :
    θ x = 0 ∧ D₂ (θ * W) x = 0 ∧ (∀ i, part i θ x = 0) ∧
      ∀ i j, part i (part j θ) x = 0 := by
  have ht : x ∉ tsupport θ := fun hz => hx (h.support hz)
  have he : θ * W =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hz => hx (h.product_support hz))
  have hd (i : Fin 3) : x ∉ tsupport (part i θ) :=
    fun hz => ht (tsupport_fderiv_apply_subset ℝ _ hz)
  have hh (i j : Fin 3) : x ∉ tsupport (part i (part j θ)) :=
    fun hz => hd j (tsupport_fderiv_apply_subset ℝ _ hz)
  exact ⟨image_eq_zero_of_notMem_tsupport ht,(RadialCutoff.jets_zero he).2,
    fun i => image_eq_zero_of_notMem_tsupport (hd i),
    fun i j => image_eq_zero_of_notMem_tsupport (hh i j)⟩

include hw

theorem remainder_apply (i j : Fin 3) (x : X) :
    remainder θ W x i j =
      ((part i θ * part j W + part j θ * part i W) + part i (part j θ) * W) x := by
  by_cases hx : x ∈ (exterior (r+1) : Set X)
  · have hw' := hw.contDiffAt ((exterior _).isOpen.mem_nhds hx)
    have h₁ : D₂ (θ * W) x i j =
        (θ x * D₂ W x i j + part i θ x * part j W x) +
        (part j θ x * part i W x + D₂ θ x i j * W x) :=
      H_smul h.smooth.contDiffAt hw' (axis i) (axis j)
    have h₂ : part i (part j θ) x = D₂ θ x i j :=
      H_apply h.smooth.contDiffAt (axis i) (axis j)
    change D₂ (θ * W) x i j - θ x * D₂ W x i j = _
    rw [h₁]
    simp only [Pi.mul_apply,Pi.add_apply,h₂]
    ring
  · obtain ⟨hz,hd,hi,hij⟩ := h.outside (W := W) hx
    simp [remainder,hz,hd,hi,hij]

theorem remainder_bound (hB : 0 ≤ B)
    (hw₂ : eLpNorm W 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B)
    (hw₁ : ∀ i, eLpNorm (part i W) 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B) :
    MemLp (remainder θ W) 2 volume ∧
    eLpNorm (remainder θ W) 2 volume ≤ ENNReal.ofReal (27 * cutoffConstant * B) := by
  have hC := mul_nonneg (zero_le_one.trans cutoffConstant_ge) hB
  have hj (i j : Fin 3) :
      MemLp (fun x => remainder θ W x i j) 2 volume ∧
        eLpNorm (fun x => remainder θ W x i j) 2 volume ≤
          ENNReal.ofReal (3 * (cutoffConstant * B)) := by
    obtain ⟨h₁,h₁'⟩ := h.first_times (exterior_part_smooth hw j) hB (hw₁ j) i
    obtain ⟨h₂,h₂'⟩ := h.first_times (exterior_part_smooth hw i) hB (hw₁ i) j
    obtain ⟨h₃,h₃'⟩ := h.second_times hw hB hw₂ i j
    rw [funext (h.remainder_apply hw i j)]
    refine ⟨(h₁.add h₂).add h₃,?_⟩
    refine (eLpNorm_add_le (h₁.add h₂).1 h₃.1 (by norm_num : 1 ≤ (2:ℝ≥0∞))).trans
      ((add_le_add ((eLpNorm_add_le h₁.1 h₂.1 (by norm_num)).trans
        (add_le_add h₁' h₂')) h₃').trans_eq ?_)
    rw [← ENNReal.ofReal_add hC hC,← ENNReal.ofReal_add (add_nonneg hC hC) hC]
    congr 1
    ring
  have hm : MemLp (remainder θ W) 2 volume :=
    memLp_piLp_iff.mpr fun i => memLp_piLp_iff.mpr fun j => (hj i j).1
  refine ⟨hm,(eLpNorm_gradient_le_sum (by norm_num : 1 ≤ (2:ℝ≥0∞))
    (fun i => (hm.eval_piLp i).1)).trans ?_⟩
  have hi (i : Fin 3) := (eLpNorm_gradient_le_sum (G := fun x => remainder θ W x i)
    (by norm_num : 1 ≤ (2:ℝ≥0∞)) (fun j => (hj i j).1.1)).trans
      (Finset.sum_le_sum (fun j _ => (hj i j).2))
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

end Cutoff
end Curvature.Harmonic.ExteriorChart
