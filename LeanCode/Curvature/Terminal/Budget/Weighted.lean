import Curvature.Extension.DatumNorms.Sizes
import Curvature.Terminal.Derivatives
import Curvature.Terminal.InitialCoordinates
import Curvature.Terminal.Interpolation
import Curvature.Calculus.ProductDerivative.Basic

/-!
# Local sizes from the weighted sizes

For `st:a2-reference-data:budget`. The weights of the derivatives of
positive order of `g-e` and of all derivatives of `k` are at least one.
Thus the entries of the first-order array have all their local Sobolev
sizes bounded by the weighted ones, uniformly over the balls. Each
derivative of `∂ᵢg` uses a distinct multi-index of `g-e`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Budget

open Harmonic (X)
open Sobolev (directional coordinateDirections axis)
open Weighted (Region Index JetIndex degree unweightedNorm weightedNorm weightedPartial derivative
  factor weight exponent vol)
open Calculus.ProductDerivative (Component)

variable {F : X → Block}

theorem directional_entry (hF : ContDiff ℝ ∞ F) (a b : Fin 3) (L : List X) :
    directional L (fun x => F x a b) = fun x => directional L F x a b := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    funext x
    have hs : ContDiffOn ℝ 1 (directional L F) univ :=
      Sobolev.directional_contDiffOn (k := 1) (j := 1 + L.length) isOpen_univ
        (hF.of_le (mod_cast le_top)).contDiffOn le_rfl
    have hd : DifferentiableAt ℝ (directional L F) x :=
      ((contDiffOn_univ.mp hs).differentiable (by simp)) x
    change fderiv ℝ (directional L fun x => F x a b) x v = fderiv ℝ (directional L F) x v a b
    rw [ih]
    exact congrArg (fun A => A v)
      ((RicciCoordinates.coord a b).hasFDerivAt.comp x hd.hasFDerivAt).fderiv

private theorem entry_le (A : Block) (i l : Fin 3) : |A i l| ≤ ‖A‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs,frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun k => A i k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun m => ∑ k, A m k ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Derivatives with nonnegative weight exponents have the weighted bound on every open set. -/
theorem entry_norm (hF : ContDiff ℝ ∞ F) (a b : Fin 3) {β : Index} {L : List X}
    (hL : L.Perm (coordinateDirections β)) {δ : ℝ} (hδ : 0 ≤ (degree β : ℝ) - δ - 3/2)
    (s : ℕ) (Ω : Region) :
    unweightedNorm Ω s (directional L fun x => F x a b) ≤
      weightedNorm ⊤ (s + degree β) δ F := by
  have hf : ContDiff ℝ ∞ fun x => F x a b := (RicciCoordinates.coord a b).contDiff.comp hF
  have hn : ContDiffOn ℝ (s + degree β : ℕ) (fun x => F x a b) Ω :=
    (hf.of_le (mod_cast le_top)).contDiffOn
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.weightedNorm_sq]
  let φ : JetIndex s ↪ JetIndex (s + degree β) :=
    ⟨fun α => ⟨α.val + β,Weighted.mem_indices.mpr (by
      rw [degree_add]
      exact Nat.add_le_add_right (Weighted.mem_indices.mp α.property) _)⟩,
      fun α γ h => Subtype.ext (add_right_cancel (congrArg Subtype.val h))⟩
  refine le_trans ?_ ((Finset.sum_map Finset.univ φ fun γ =>
    eLpNorm (weightedPartial ⊤ δ γ.val F) 2 (vol ⊤) ^ 2).symm.trans_le
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))
  refine Finset.sum_le_sum fun α _ => pow_le_pow_left₀ zero_le ?_ _
  have hd : degree α.val + degree β ≤ s + degree β :=
    Nat.add_le_add_right (Weighted.mem_indices.mp α.property) _
  have h₁ := derivative_directional hn hL hd
  have h₂ := Weighted.derivative_classical hn (α := α.val + β) (by rwa [degree_add])
  have h₃ := Extension.DatumNorms.derivative_smooth hF (α.val + β)
  rw [eLpNorm_congr_ae (h₁.trans h₂)]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [Weighted.vol_top]
  refine eLpNorm_mono_ae ?_
  filter_upwards [h₃] with x hx
  have he : Mixed.derivs axis (α.val + β) (fun x => F x a b) x =
      Mixed.derivs axis (α.val + β) F x a b := by
    rw [Mixed.derivs_axis,Mixed.derivs_axis,directional_entry hF]
  have hw : 1 ≤ factor δ (α.val + β) x := by
    refine Real.one_le_rpow (Weighted.weight_ge_one x) ?_
    rw [exponent,degree_add,Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) (degree α.val)]
  change _ ≤ ‖factor δ (α.val + β) x • derivative ⊤ (α.val + β) F x‖
  rw [hx,norm_smul,Real.norm_of_nonneg (Weighted.factor_pos _ _ _).le,he]
  exact (entry_le _ a b).trans (le_mul_of_one_le_left (norm_nonneg _) hw)

/-- `M_j` with the full weighted square norms, `e` the Euclidean metric. -/
def coordinateSize (g k : BilinearField 𝓘(ℝ,X) X) (j : ℕ) : ℝ≥0∞ :=
  weightedNorm ⊤ (j+2) (-1/2) (fun y => components g y - 1) +
    weightedNorm ⊤ (j+1) (-3/2) (components k)

theorem weightedNorm_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Region) {s t : ℕ} (h : s ≤ t) (δ : ℝ) (f : X → E) :
    weightedNorm Ω s δ f ≤ weightedNorm Ω t δ f := by
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.weightedNorm_sq,Weighted.weightedNorm_sq]
  let φ : JetIndex s ↪ JetIndex t :=
    ⟨fun α => ⟨α.val,Weighted.mem_indices.mpr ((Weighted.mem_indices.mp α.property).trans h)⟩,
      fun α γ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  exact (Finset.sum_map Finset.univ φ fun γ =>
    eLpNorm (weightedPartial Ω δ γ.val f) 2 (vol Ω) ^ 2).symm.trans_le
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

theorem coordinateSize_mono (g k : BilinearField 𝓘(ℝ,X) X) : Monotone (coordinateSize g k) :=
  fun _ _ h => add_le_add (weightedNorm_mono _ (Nat.add_le_add_right h _) _ _)
    (weightedNorm_mono _ (Nat.add_le_add_right h _) _ _)

/-- Every entry of `(∂g,k)` on every ball. The value of `g-e` does not occur. -/
theorem component_size {g k : BilinearField 𝓘(ℝ,X) X} (hg : ContDiff ℝ ∞ (components g))
    (hk : ContDiff ℝ ∞ (components k)) (c : Component) (a : ℕ) (ρ : ℝ) :
    unweightedNorm (Weighted.ball ρ) (1+a) (c.value (components g) (components k)) ≤
      coordinateSize g k a := by
  cases c with
  | metric i p q =>
    refine le_add_right ?_
    let β : Index := Weighted.multiplicity ![i]
    have hβ : degree β = 1 := Weighted.degree_multiplicity _
    have hp : [axis i].Perm (coordinateDirections β) := by
      rw [← directions_single]
      exact Weighted.directions_perm ![i]
    have h := entry_norm (F := fun y => components g y - 1) (hg.sub contDiff_const) p q hp
      (δ := -1/2) (by rw [hβ]; norm_num) (1+a) (Weighted.ball ρ)
    rw [hβ,show 1+a+1 = a+2 by omega] at h
    refine le_of_eq_of_le (congrArg _ (funext fun x => ?_)) h
    have hd : DifferentiableAt ℝ (components g) x := (hg.differentiable (by simp)) x
    have hs : (fun x => (components g x - 1) p q) =
        fun x => components g x p q - (1 : Block) p q := rfl
    change RicciCoordinates.part i (components g) x p q =
      fderiv ℝ (fun x => (components g x - 1) p q) x (axis i)
    rw [hs,fderiv_sub_const,← RicciCoordinates.part_coord hd]
    rfl
  | second p q =>
    refine le_add_left ?_
    have hz : degree (0 : Index) = 0 := by simp [degree]
    have h := entry_norm hk p q (β := 0) (L := [])
      (by rw [Sobolev.coordinateDirections_zero]) (δ := -3/2)
      (by rw [hz]; norm_num) (1+a) (Weighted.ball ρ)
    rw [hz,add_zero,Nat.add_comm 1 a] at h
    rw [Nat.add_comm 1 a]
    exact h

end Curvature.Terminal.Budget
