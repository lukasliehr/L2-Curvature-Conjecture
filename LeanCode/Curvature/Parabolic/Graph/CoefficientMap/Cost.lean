import Curvature.Parabolic.Graph.CoefficientMap.Compact
import Curvature.Calculus.Products

/-!
# Attained derivative maxima and partition constants

The input derivative bound is used only on nonempty blocks.
Order zero uses the empty partition and the value norm.
-/

open Filter Set Metric
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient
set_option synthInstance.maxSize 512

open Sobolev (directional)

def magnitude (i : ℕ) (z : Input) := ‖iteratedFDeriv ℝ i coeff z‖

theorem magnitude_zero (z : Input) : magnitude 0 z = ‖coeff z‖ :=
  norm_iteratedFDeriv_zero

def E (i : ℕ) (ρ M : ℝ) := sSup (magnitude i '' compactSet ρ M)

def partitionCost (m : ℕ) (ρ M : ℝ) :=
  ∑ π : OrderedFinpartition m, E π.length ρ M * (1+5*M)^π.length

def cost (n : ℕ) (ρ M : ℝ) :=
  ∑ m ∈ Finset.range (n+1), (Nat.choose (m+5) 5 : ℝ) * partitionCost m ρ M

variable {ρ M ρ' M' : ℝ} {z : Input}

theorem magnitude_continuous (i : ℕ) : ContinuousOn (magnitude i) V := by
  intro z hz
  exact ((coeff_smooth.contDiffAt (open_V.mem_nhds hz)).continuousAt_iteratedFDeriv
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)).norm.continuousWithinAt

theorem magnitude_compact (i : ℕ) (ρ M : ℝ) :
    IsCompact (magnitude i '' compactSet ρ M) :=
  (compactSet_compact ρ M).image_of_continuousOn
    ((magnitude_continuous i).mono compactSet_subset)

theorem E_attained (i : ℕ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) :
    ∃ z ∈ compactSet ρ M, magnitude i z = E i ρ M :=
  (magnitude_compact i ρ M).sSup_mem ((compactSet_nonempty hρ hM).image _)

theorem magnitude_le (i : ℕ) (hz : z ∈ compactSet ρ M) : magnitude i z ≤ E i ρ M :=
  le_csSup (magnitude_compact i ρ M).bddAbove (mem_image_of_mem _ hz)

theorem E_nonneg (i : ℕ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) : 0 ≤ E i ρ M := by
  obtain ⟨z,hz⟩ := compactSet_nonempty hρ hM
  exact (norm_nonneg _).trans (magnitude_le i hz)

theorem E_mono (i : ℕ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (h : ρ ≤ ρ') (h' : M ≤ M') :
    E i ρ M ≤ E i ρ' M' := by
  obtain ⟨z,hz,hz'⟩ := E_attained i hρ hM
  exact hz'.symm.trans_le (magnitude_le i (compactSet_mono h h' hz))

theorem partitionCost_nonneg (m : ℕ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) : 0 ≤ partitionCost m ρ M :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (E_nonneg _ hρ hM) (by positivity)

theorem cost_nonneg (n : ℕ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) : 0 ≤ cost n ρ M :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (partitionCost_nonneg _ hρ hM)

theorem cost_mono (n : ℕ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (h : ρ ≤ ρ') (h' : M ≤ M') :
    cost n ρ M ≤ cost n ρ' M' :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun π _ => mul_le_mul (E_mono _ hρ hM h h')
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+5*M ≤ 1+5*M') π.length)
      (by positivity) (E_nonneg _ (hρ.trans h) (hM.trans h'))) (Nat.cast_nonneg _)

theorem directional_bound {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {J : V₀ → Input} {w : V₀} {m : ℕ} (hJ : ContDiff ℝ ∞ J)
    (hv : ∀ x, J x ∈ V) (hs : J w ∈ compactSet ρ M)
    (v : Fin m → V₀)
    (hb : ∀ k, 0 < k → k ≤ m → ∀ e : Fin k → Fin m,
      ‖directional (List.ofFn (v ∘ e)) J w‖ ≤ 1+5*M) :
    ‖directional (List.ofFn v) (coeff ∘ J) w‖ ≤ partitionCost m ρ M := by
  rw [Calculus.directional_composition isOpen_univ open_V coeff_smooth hJ.contDiffOn
    (fun x _ => hv x) (mem_univ w) v]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  refine ((iteratedFDeriv ℝ π.length coeff (J w)).le_opNorm _).trans ?_
  have hi := magnitude_le π.length hs
  refine mul_le_mul hi ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    ((norm_nonneg _).trans hi)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod (s := Finset.univ) (fun _ _ => norm_nonneg _)
      (fun i _ => hb _ (π.partSize_pos i) (π.partSize_le i) (π.emb i))

end Curvature.Parabolic.Graph.Coefficient
