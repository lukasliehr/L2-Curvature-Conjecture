import Curvature.Wave.Normal.Operator
import Curvature.Wave.Normal.System

/-!
# The wave equation and the first-order system for distributions

For `st:fd160-1:normal-system`. The entries of the inverse normal metric reduce the divergence
to `-∂_t(μ∂_tu) + ∂_i(h^{ij}∂_ju)`. The Leibniz rule turns this into the row of P. The other rows
hold by commutation of distributional derivatives and the symmetry of h.
-/

open Matrix Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Wave.Normal

open CoordinateMetric (Mat)
open Einstein (block)
open LineDeriv (lineDerivOp_sum lineDerivOp_neg)
open Restart.Completed (mulDist deriv_comm leibniz smooth_partial)

theorem entry_operator {q : ℕ} (A : Mat q) (i j : Fin q) :
    entry (euclideanOperator A) i j = A i j := by
  change (A *ᵥ (Pi.single j 1)) i = A i j
  rw [Matrix.mulVec_single_one]
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Opens (Point 3)}

theorem act_five {A : Point 3 → Operator 5} (h : ContDiffOn ℝ ∞ A O) (U : Fin 5 → 𝓓'(O, F))
    (i : Fin 5) : act h U i = mulDist (smooth_entries h i 0) (U 0) +
      (mulDist (smooth_entries h i 1) (U 1) +
        ∑ k : Fin 3, mulDist (smooth_entries h i k.succ.succ) (U k.succ.succ)) := sum_five _

namespace NormalMetric

variable {a b Λ : ℝ} (N : NormalMetric a b Λ) (hO : (O : Set (Point 3)) ⊆ Ioo a b ×ˢ univ)
include hO

omit N in
theorem sub_strip : (O : Set (Point 3)) ⊆ strip a b :=
  hO.trans (prod_mono Ioo_subset_Icc_self subset_rfl)

theorem smoothOn : SmoothOn N.system O where
  A₀ := N.smooth_A₀.mono (sub_strip hO)
  A j := (N.smooth_A j).mono (sub_strip hO)
  B := N.smooth_B.mono (sub_strip hO)

theorem smooth_μ' : ContDiffOn ℝ ∞ N.μ O := N.smooth_μ.mono (sub_strip hO)
theorem smooth_ρ' : ContDiffOn ℝ ∞ N.ρ O := N.smooth_ρ.mono (sub_strip hO)
theorem smooth_time' : ContDiffOn ℝ ∞ (timeD a b N.μ) O := N.smooth_time.mono (sub_strip hO)
theorem smooth_h' (i j : Fin 3) : ContDiffOn ℝ ∞ (fun p => N.h p i j) O :=
  (N.smooth_h i j).mono (sub_strip hO)
theorem smooth_divh' (j : Fin 3) : ContDiffOn ℝ ∞ (N.divh j) O :=
  (N.smooth_divh j).mono (sub_strip hO)

/-- The normal metric is a smooth Lorentz matrix field on open subsets of the slab interior. -/
theorem metricOn : MetricOn N.metric O where
  smooth := by
    let L : Mat 3 →ₗ[ℝ] Mat 4 :=
      { toFun := fun H => block 0 0 0 H
        map_add' := fun H K => by
          ext i j
          cases i using Fin.cases <;> cases j using Fin.cases <;> simp
        map_smul' := fun c H => by
          ext i j
          cases i using Fin.cases <;> cases j using Fin.cases <;> simp }
    have hs := (N.smooth_n.pow 2).neg.smul (contDiffOn_const (c := (block 1 0 0 0 : Mat 4))) |>.add
      (L.toContinuousLinearMap.contDiff.comp_contDiffOn N.smooth_g)
    refine (hs.mono (sub_strip hO)).congr fun p _ => ?_
    ext i j
    change block (-(N.n p ^ 2)) 0 0 (N.g p) i j =
      -(N.n p ^ 2) * block 1 0 0 0 i j + block 0 0 0 (N.g p) i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp
  lorentz p hp := N.lorentz (sub_strip hO hp)

/-- The operator `□` of the normal metric on distributions. -/
def box (u : 𝓓'(O, F)) : 𝓓'(O, F) := (N.metricOn hO).box u

section Rows

variable (U : Fin 5 → 𝓓'(O, F))

theorem mass_rows : act (N.smoothOn hO).A₀ U 0 = U 0 ∧
    act (N.smoothOn hO).A₀ U 1 = mulDist (N.smooth_μ' hO) (U 1) ∧
    ∀ i : Fin 3, act (N.smoothOn hO).A₀ U i.succ.succ =
      ∑ k, mulDist (N.smooth_h' hO i k) (U k.succ.succ) := by
  have h (i j : Fin 5) : ∀ p ∈ O, entry (N.system.A₀ p) i j = mass (N.μ p) (N.h p) i j :=
    fun p _ => entry_operator _ i j
  refine ⟨?_,?_,fun i => ?_⟩
  · rw [act_five,mulDist_one _ (h 0 0),mulDist_zero _ (h 0 1),
      Finset.sum_eq_zero fun k _ => mulDist_zero _ (h 0 k.succ.succ) _,add_zero,add_zero]
  · rw [act_five,mulDist_zero _ (h 1 0),mulDist_congr _ (N.smooth_μ' hO) (h 1 1),
      Finset.sum_eq_zero fun k _ => mulDist_zero _ (h 1 k.succ.succ) _,add_zero,zero_add]
  · rw [act_five,mulDist_zero _ (h i.succ.succ 0),mulDist_zero _ (h i.succ.succ 1),zero_add,
      zero_add]
    exact Finset.sum_congr rfl fun k _ =>
      mulDist_congr _ (N.smooth_h' hO i k) (h i.succ.succ k.succ.succ) _

theorem flux_rows (m : Fin 3) : act ((N.smoothOn hO).A m) U 0 = 0 ∧
    act ((N.smoothOn hO).A m) U 1 = -∑ k, mulDist (N.smooth_h' hO m k) (U k.succ.succ) ∧
    ∀ i : Fin 3, act ((N.smoothOn hO).A m) U i.succ.succ = -mulDist (N.smooth_h' hO m i) (U 1) := by
  have h (i j : Fin 5) : ∀ p ∈ O, entry (N.system.A m p) i j = flux (N.h p m) i j :=
    fun p _ => entry_operator _ i j
  refine ⟨?_,?_,fun i => ?_⟩
  · rw [act_five,mulDist_zero _ (h 0 0),mulDist_zero _ (h 0 1),
      Finset.sum_eq_zero fun k _ => mulDist_zero _ (h 0 k.succ.succ) _,add_zero,add_zero]
  · rw [act_five,mulDist_zero _ (h 1 0),mulDist_zero _ (h 1 1),zero_add,zero_add,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      mulDist_neg _ (N.smooth_h' hO m k) (h 1 k.succ.succ) _
  · rw [act_five,mulDist_zero _ (h i.succ.succ 0),
      mulDist_neg _ (N.smooth_h' hO m i) (h i.succ.succ 1),
      Finset.sum_eq_zero fun k _ => mulDist_zero _ (h i.succ.succ k.succ.succ) _,add_zero,zero_add]

theorem low_rows : act (N.smoothOn hO).B U 0 = -U 1 ∧
    act (N.smoothOn hO).B U 1 = mulDist (N.smooth_time' hO) (U 1) -
      ∑ k, mulDist (N.smooth_divh' hO k) (U k.succ.succ) ∧
    ∀ i : Fin 3, act (N.smoothOn hO).B U i.succ.succ = 0 := by
  have h (i j : Fin 5) : ∀ p ∈ O, entry (N.system.B p) i j =
      low (timeD a b N.μ p) (fun j => N.divh j p) i j := fun p _ => entry_operator _ i j
  refine ⟨?_,?_,fun i => ?_⟩
  · rw [act_five,mulDist_zero _ (h 0 0),mulDist_neg _ contDiffOn_const (h 0 1),
      mulDist_one _ (fun _ _ => rfl),
      Finset.sum_eq_zero fun k _ => mulDist_zero _ (h 0 k.succ.succ) _,add_zero,zero_add]
  · rw [act_five,mulDist_zero _ (h 1 0),mulDist_congr _ (N.smooth_time' hO) (h 1 1),zero_add,
      sub_eq_add_neg,← Finset.sum_neg_distrib]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ =>
      mulDist_neg _ (N.smooth_divh' hO k) (h 1 k.succ.succ) _)
  · rw [act_five,mulDist_zero _ (h i.succ.succ 0),mulDist_zero _ (h i.succ.succ 1),
      Finset.sum_eq_zero fun k _ => mulDist_zero _ (h i.succ.succ k.succ.succ) _,add_zero,add_zero]

end Rows

/-- The divergence of the normal metric, `-∂_t(μ∂_tu) + ∂_i(h^{ij}∂_ju)`. -/
theorem divergence_eq (u : 𝓓'(O, F)) : (N.metricOn hO).divergence u =
    -(∂_{direction (d := 3) 0} (mulDist (N.smooth_μ' hO)
      (∂_{direction (d := 3) 0} u : 𝓓'(O, F))) : 𝓓'(O, F)) +
    ∑ i : Fin 3, ∂_{direction i.succ} (∑ j : Fin 3, mulDist (N.smooth_h' hO i j)
      (∂_{direction j.succ} u : 𝓓'(O, F)) : 𝓓'(O, F)) := by
  have he (i j : Fin 4) : ∀ p ∈ O, CoordinateMetric.ρ (d := 3) (N.metric p) * (N.metric p)⁻¹ i j =
      N.ρ p * block (-(N.n p ^ 2)⁻¹) 0 0 (N.g p)⁻¹ i j := fun p hp => by
    rw [N.metric_density (sub_strip hO hp),N.metric_inverse (sub_strip hO hp)]
  have h₀₀ : ∀ p ∈ O, CoordinateMetric.ρ (d := 3) (N.metric p) * (N.metric p)⁻¹ 0 0 = -N.μ p :=
    fun p hp => (he 0 0 p hp).trans (mul_neg _ _)
  have h₀₁ (j : Fin 3) : ∀ p ∈ O,
      CoordinateMetric.ρ (d := 3) (N.metric p) * (N.metric p)⁻¹ 0 j.succ = 0 :=
    fun p hp => (he 0 j.succ p hp).trans (mul_zero _)
  have h₁₀ (i : Fin 3) : ∀ p ∈ O,
      CoordinateMetric.ρ (d := 3) (N.metric p) * (N.metric p)⁻¹ i.succ 0 = 0 :=
    fun p hp => (he i.succ 0 p hp).trans (mul_zero _)
  have h₁₁ (i j : Fin 3) : ∀ p ∈ O,
      CoordinateMetric.ρ (d := 3) (N.metric p) * (N.metric p)⁻¹ i.succ j.succ = N.h p i j :=
    fun p hp => he i.succ j.succ p hp
  rw [MetricOn.divergence,Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Fin.sum_univ_succ,Finset.sum_eq_zero fun j _ => mulDist_zero _ (h₀₁ j) _,add_zero,
      mulDist_neg _ (N.smooth_μ' hO) h₀₀,lineDerivOp_neg]
  · rw [Fin.sum_univ_succ,mulDist_zero _ (h₁₀ i),zero_add]
    exact congrArg (fun T : 𝓓'(O, F) => (∂_{direction i.succ} T : 𝓓'(O, F)))
      (Finset.sum_congr rfl fun j _ => mulDist_congr _ (N.smooth_h' hO i j) (h₁₁ i j) _)

end NormalMetric
end Curvature.Wave.Normal
