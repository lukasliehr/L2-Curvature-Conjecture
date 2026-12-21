import Curvature.Graph.Envelopes.First

/-!
# Weighted graph envelopes

Part 6, `st:fd030-3:coefficients`, envelope estimates. The constants
work simultaneously on all labels and for every member. The functions
`Ldepth` and `Hdepth` make precise the last input order that can occur
in each norm estimate.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Envelopes

open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (maximum maximum_continuous)
open Labels (larger patch)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {β : ℝ} {j : ℕ}

def Lcost (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) (j : ℕ) := 4 * cost Z B β j

def Hcost (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) (m : ℕ) :=
  3*(firstCost Z B β * firstCost Z B β) + ∑ j ∈ orders m, 3 * upper Z B β j

theorem Lcost_finite (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) (j : ℕ) : Lcost Z B β j < ⊤ :=
  ENNReal.mul_lt_top (by norm_num) (cost_finite Z B β j)

theorem Hcost_finite (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) (m : ℕ) : Hcost Z B β m < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top (firstCost_finite ..) (firstCost_finite ..)),
    ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.mul_lt_top (by norm_num) (upper_finite ..)⟩

def Ldepth (β : ℝ) (j : ℕ) := if j = 1 then depth β 2 else depth β j

def Hdepth (β : ℝ) (m : ℕ) := (orders m).sup (depth β)

theorem firstCost_congr (Z : Plan L Λ M) {B B' : ℕ → ℝ} (β : ℝ)
    (he : ∀ k, 3 ≤ k → k ≤ depth β 2 → B k = B' k) :
    firstCost Z B β = firstCost Z B' β := by
  have hh := Z.c.jet_congr (B := B) (B' := B') (le_refl 1) (fun j hj hj' => by omega)
  rw [firstCost,firstCost,ballCost,ballCost,hh,
    sliceCost_congr Z B B' 1 (fun _ _ _ => by omega),upper_congr Z β (by norm_num : 1 ≤ 2) he]

theorem Lcost_congr (Z : Plan L Λ M) {B B' : ℕ → ℝ} (β : ℝ) (hj : 1 ≤ j)
    (he : ∀ k, 3 ≤ k → k ≤ Ldepth β j → B k = B' k) :
    Lcost Z B β j = Lcost Z B' β j := by
  unfold Lcost cost
  by_cases hh : j = 1
  · rw [if_pos hh,if_pos hh,firstCost_congr Z β (B := B) (B' := B') (by simpa [Ldepth,hh] using he)]
  · rw [if_neg hh,if_neg hh,upper_congr Z β hj (B := B) (B' := B') (by simpa [Ldepth,hh] using he)]

theorem Hcost_congr (Z : Plan L Λ M) {B B' : ℕ → ℝ} (β : ℝ) (m : ℕ)
    (he : ∀ k, 3 ≤ k → k ≤ Hdepth β m → B k = B' k) :
    Hcost Z B β m = Hcost Z B' β m := by
  have hh (i : ℕ) (hi : i ∈ orders m) : ∀ k, 3 ≤ k → k ≤ depth β i → B k = B' k :=
    fun k hk hk' => he k hk (hk'.trans (Finset.le_sup (f := depth β) hi))
  rw [Hcost,Hcost,firstCost_congr Z β (hh 2 (Finset.mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩))]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => congrArg (3 * ·)
    (upper_congr Z β ((by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hi).1) (hh i hi)))

theorem hSize_add (U : Spaces.Patch) (β : ℝ) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    hSize U β (f+g) ≤ hSize U β f + hSize U β g := by
  have he : U.weighted β (f+g) = U.weighted β f + U.weighted β g :=
    funext fun _ => smul_add _ _ _
  have hb (p : ℝ≥0∞) (hp : 1 ≤ p) :=
    eLpNorm_add_le (weighted_measurable U hf β) (weighted_measurable U hg β) hp
  rw [hSize,hSize,hSize,he]
  refine (add_le_add (add_le_add (hb 2 (by norm_num))
    (eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable
      (by norm_num : (1:ℝ≥0∞) ≤ 4))) (hb 6 (by norm_num))).trans_eq ?_
  ac_rfl

private theorem continuous_sum (s : Finset ℕ) {f : ℕ → X → ℝ} (hf : ∀ j, Continuous (f j)) :
    Continuous (∑ j ∈ s, f j) := by
  rw [show (∑ j ∈ s, f j) = fun x => ∑ j ∈ s, f j x from funext fun _ => Finset.sum_apply ..]
  exact continuous_finsetSum _ fun i _ => hf i

theorem hSize_sum (U : Spaces.Patch) (β : ℝ) (s : Finset ℕ) {f : ℕ → X → ℝ}
    (hf : ∀ j, Continuous (f j)) :
    hSize U β (∑ j ∈ s, f j) ≤ ∑ j ∈ s, hSize U β (f j) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : U.weighted β (0 : X → ℝ) = 0 := funext fun x => smul_zero _
    simp [hSize,hz]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (hSize_add U β (hf j) (continuous_sum s hf)).trans
      (add_le_add le_rfl ih)

variable [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]
    {A : Type*} {P : Input L A Λ M B} (O : Output Z P) (α : A) (i : Strip.Index Z)

theorem L_bound (hβ : β ∈ Ico (0:ℝ) 1) (hj : 1 ≤ j) :
    lSize (larger Z.selection i) β (maximum O α i j) ≤ Lcost Z B β j :=
  (control O α i hβ hj).total

theorem H_bound (hβ : β ∈ Ico (0:ℝ) 1) (m : ℕ) :
    hSize (larger Z.selection i) β (H O α i m) ≤ Hcost Z B β m := by
  let U := larger Z.selection i
  let f := maximum O α i
  have he : H O α i m = (fun x => f 1 x ^ 2) + ∑ j ∈ orders m, f j := by
    funext x
    rw [Pi.add_apply,Finset.sum_apply]
    rfl
  have hh : Control U β (f 1) (firstCost Z B β) := by
    simpa [cost] using control O α i hβ (le_refl 1)
  have hc : ∀ j, Continuous (f j) := maximum_continuous O α i
  rw [he]
  refine (hSize_add U β ((hc 1).pow 2) (continuous_sum (orders m) hc)).trans
    (add_le_add (square_bound (hc 1) hh) ((hSize_sum U β (orders m) hc).trans ?_))
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨h₂,h⟩ := upper_bound O α i hβ (Finset.mem_Icc.mp hj).1
  exact (add_le_add (add_le_add h₂ h.four) h.six).trans_eq (by ring)

theorem H_patch (hβ : β ∈ Ico (0:ℝ) 1) (m : ℕ) :
    (patch Z.selection i).size β 2 (H O α i m) ≤ Hcost Z B β m := by
  have hm := Measure.restrict_mono_set (volume : Measure X) (Labels.working_sub Z.selection i)
  exact (add_le_add (eLpNorm_mono_measure _ hm) (eLpNorm_mono_measure _ hm)).trans
    (le_self_add.trans (H_bound O α i hβ m))

theorem H_plus_patch (hβ : β ∈ Ico (0:ℝ) 1) (m : ℕ) :
    (patch Z.selection i).size β 6 (H O α i m + maximum O α i 1) ≤
      Hcost Z B β m + Lcost Z B β 1 := by
  let U := larger Z.selection i
  let f := H O α i m
  let g := maximum O α i 1
  have hf := H_continuous O α i m
  have hg := maximum_continuous O α i 1
  have hm := Measure.restrict_mono_set (volume : Measure X) (Labels.working_sub Z.selection i)
  have he : U.weighted β (f+g) = U.weighted β f + U.weighted β g :=
    funext fun _ => smul_add _ _ _
  refine (add_le_add (eLpNorm_mono_measure (U.weighted β (f+g)) hm)
    (eLpNorm_mono_measure (f+g) hm)).trans ?_
  rw [he]
  refine (add_le_add (eLpNorm_add_le (weighted_measurable U hf β)
    (weighted_measurable U hg β) (by norm_num : (1:ℝ≥0∞) ≤ 6))
    (eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable
      (by norm_num : (1:ℝ≥0∞) ≤ 4))).trans ?_
  rw [add_add_add_comm,add_comm (eLpNorm (U.weighted β f) 6 _)]
  refine add_le_add (le_trans ?_ (H_bound O α i hβ m))
    (le_trans ?_ (L_bound O α i hβ (le_refl 1)))
  · exact add_le_add le_add_self le_rfl
  · exact add_le_add le_add_self le_rfl

end Curvature.Graph.Envelopes
