import Curvature.Graph.Ambient.Mass

/-!
# Components of the localized second jet

Fix the last two letters of the desired ordered word. Leibniz on the
other letters leaves a term of order 2 through 2+n on the field. Thus
no lower jet is needed in the unweighted high-order input.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap
noncomputable section

namespace Curvature.Graph.Ambient
open Weighted (X)
open Sobolev (Domain axis directional MultiIndex coordinateDirections Hs)
open Einstein (point spacetime)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Weighted (weight weight_pos weight_ge_one)

local notation "F" => Einstein.X

open Mixed (word derivs binomial subindices)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : F → V} {Y : ℝ × X → X} {D : Set X} {a T β S : ℝ} {j n : ℕ} {N : ℕ → ℝ}

variable {w : List (Fin 4)} {x : X}

def localized (a : ℝ) (x : X) (w : List (Fin 4)) (Q : F → V) :=
  cutoff a x • directional (w.map axis) Q

theorem localized_smooth (ha : 0 < a) (hQ : ContDiffOn ℝ ∞ Q (openSlab a))
    (x : X) (w : List (Fin 4)) : ContDiff ℝ ∞ (localized a x w Q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ openSlab a
  · exact (cutoff_smooth a x).contDiffAt.smul
      ((word_smooth hQ _).contDiffAt ((isOpen_openSlab a).mem_nhds hz))
  apply contDiffAt_const.congr_of_eventuallyEq
  have he := notMem_tsupport_iff_eventuallyEq.mp
    (fun h => hz (in_slab ha x (cutoff_subset ha x h)))
  filter_upwards [he] with y hy
  rw [localized,Pi.smul_apply',hy,Pi.zero_apply,zero_smul]

theorem localized_compact (a : ℝ) (x : X) (w : List (Fin 4)) (Q : F → V) :
    HasCompactSupport (localized a x w Q) := (cutoff_compact a x).smul_right

theorem directional_support {f : F → V} (vs : List F) :
    tsupport (directional vs f) ⊆ tsupport f := by
  induction vs with
  | nil => exact subset_rfl
  | cons v vs ih =>
    rw [directional]
    exact (tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := directional vs f) v).trans ih

theorem localized_zero (ha : 0 < a) (w : List (Fin 4)) (Q : F → V) (vs : List F)
    {z : F} (hz : z ∉ cylinder a x) :
    directional vs (localized a x w Q) z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hz (cutoff_subset ha x
    (tsupport_smul_subset_left (cutoff a x) _ (directional_support vs h))))

theorem weight_near {z : F} (hx : z ∈ cylinder a x) :
    weight x ≤ 3 * weight (spacetime.symm z).2 := by
  let y := (spacetime.symm z).2
  have he := Weighted.weight_add_le y (x-y)
  rw [show y + (x-y) = x by abel] at he
  have ht : ‖x-y‖ < 2 := by rw [← dist_eq_norm,dist_comm]; exact hx.2
  change _ ≤ 3 * weight y
  linarith [weight_ge_one y]

theorem weighted_low (ha : 0 < a) (hw : w.length = 2)
    (hfin : mass a n Q x < ⊤) :
    weight x * (eLpNorm (localized a x w Q) 2 volume).toReal ≤
      3 * Real.sqrt (mass a n Q x).toReal := by
  have he : (eLpNorm (weight x • localized a x w Q) 2 volume).toReal =
      weight x * (eLpNorm (localized a x w Q) 2 volume).toReal := by
    rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_enorm,Real.norm_of_nonneg (weight_pos x).le]
  rw [← he]
  refine local_norm (by norm_num : (0:ℝ) ≤ 3) (fun z hz => ?_) (fun z hz => ?_) hfin
  · rw [Pi.smul_apply,show localized a x w Q z = 0 from localized_zero ha w Q [] hz,smul_zero]
  · have hh : ‖weight (spacetime.symm z).2 • jet 2 Q z‖ ≤ Real.sqrt (raw n Q z) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [norm_smul,Real.norm_of_nonneg (weight_pos _).le] at hh
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (weight_pos _).le,
      localized,Pi.smul_apply',norm_smul]
    have hl := (mul_le_of_le_one_left (norm_nonneg _) (cutoff_small a x z)).trans
      (word_bound Q w hw z)
    refine (mul_le_mul (weight_near hz) hl (by positivity)
      (mul_nonneg (by norm_num) (weight_pos _).le)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem length_word (α : MultiIndex 4) : (word α).length = ∑ i, α i := by
  simp only [word,List.length_flatMap,List.length_replicate,
    ← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem remaining_le (hw : w.length = 2) (Q : F → V) (z : F) (α : MultiIndex 4)
    (hα : (∑ i, α i) ≤ n) :
    ‖derivs axis α (directional (w.map axis) Q) z‖ ≤ Real.sqrt (raw n Q z) := by
  let k := (word α).length
  have hk : k ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((length_word α).trans_le hα))
  rw [derivs,← append,← List.map_append]
  refine (word_bound Q _ (i := 2+k) (by rw [List.length_append,hw,Nat.add_comm]) z).trans ?_
  refine Real.le_sqrt_of_sq_le (le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _)))
  exact Finset.single_le_sum (f := fun m => ‖jet (2+m) Q z‖^2) (fun _ _ => sq_nonneg _) hk

def partialCost (a : ℝ) (α : MultiIndex 4) :=
  ∑ b ∈ subindices α, (binomial α b : ℝ) * (derivative_size a b).choose

theorem partialCost_nonneg (a : ℝ) (α : MultiIndex 4) : 0 ≤ partialCost a α :=
  Finset.sum_nonneg fun b _ => mul_nonneg (Nat.cast_nonneg _) (derivative_size a b).choose_spec.1

theorem partial_size (ha : 0 < a) (hw : w.length = 2)
    (hQ : ContDiffOn ℝ ∞ Q (openSlab a)) (hfin : mass a n Q x < ⊤)
    (α : MultiIndex 4) (hα : (∑ i, α i) ≤ n) :
    (eLpNorm (directional (coordinateDirections α) (localized a x w Q)) 2 volume).toReal ≤
    partialCost a α * Real.sqrt (mass a n Q x).toReal := by
  refine local_norm (partialCost_nonneg _ _) (fun _ hz => localized_zero ha w Q _ hz)
    (fun z hz => ?_) hfin
  have he := Mixed.product_open (ContinuousLinearMap.lsmul ℝ (E := V) ℝ) axis
    (isOpen_openSlab a) (cutoff_smooth a x).contDiffOn (word_smooth hQ (w.map axis)) α
    (in_slab ha x hz)
  rw [← Mixed.derivs_axis]
  refine le_trans (le_of_eq (congrArg norm he)) ?_
  rw [partialCost,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_nsmul_le.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  change ‖derivs axis b (cutoff a x) z • derivs axis (α-b) (directional (w.map axis) Q) z‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul ((derivative_size a b).choose_spec.2 x z)
    (remaining_le hw Q z _ ((Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans hα))
    (norm_nonneg _) (derivative_size a b).choose_spec.1

end Curvature.Graph.Ambient
