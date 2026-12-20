import Curvature.Extension.Classical.Interior.JetIdentity
import Curvature.Calculus.Principal

/-!
# The local nonlinear derivative estimate

Only the one-block partition can involve a derivative of the full
order. We estimate that term using an arbitrary bounded extension of
this one derivative. Every proper partition uses extensions of strictly
lower derivatives. The small coefficient is independent of the order.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

open Calculus Residual
attribute [local instance] correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000

variable {m n : ℕ} {S : Set X} {v w : X → CorrectionValue} {z : Correction}
    {u : X → SourceValue} {E A B : ℝ}

private theorem applied_bound {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : D → F) (x : D) (y : Fin m → D)
    (hy : ∀ i, ‖y i‖ ≤ B) :
    ‖iteratedFDeriv ℝ m f x y‖ ≤ ‖iteratedFDeriv ℝ m f x‖ * B ^ m := by
  refine ((iteratedFDeriv ℝ m f x).le_opNorm y).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg (y i)) (fun i _ => hy i)

theorem localized_norm (hS : MeasurableSet S) (hz : ‖z‖ < τ)
    (hv : ContDiff ℝ ∞ v) (hr : Represents z v)
    {U : Fin m → Correction} {W : Fin m → X → CorrectionValue}
    (hw : ∀ i, ContDiff ℝ ∞ (W i)) (hU : ∀ i, Represents (U i) (W i))
    (he : ∀ i, Extends S (W i) B) :
    ‖readSource S (iteratedFDeriv ℝ m N z U)‖ ≤ ‖iteratedFDeriv ℝ m N z‖ * B ^ m := by
  choose U' hB W' hw' _ hU' he' using he
  rw [higher_local hS hz hv hr hw hw' hU hU' (fun i => (he' i).symm)]
  exact (readSource_bound _ _).trans (applied_bound N z U' hB)

private theorem derivative_bound {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : D → F) (x y : D) (hy : ‖y‖ ≤ B) :
    ‖fderiv ℝ f x y‖ ≤ ‖fderiv ℝ f x‖ * B :=
  (fderiv ℝ f x).le_opNorm_of_le hy

theorem principal_norm (hS : MeasurableSet S) (hz : ‖z‖ < τ)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hr : Represents z v)
    (σ : Fin m → X) (he : Extends S (jet σ v) B) :
    ‖readSource S (fderiv ℝ N z (jet σ (fun h => translateCorrection h z) 0))‖ ≤
      ‖fderiv ℝ N z‖ * B := by
  obtain ⟨y,hy,w,hw,_,hU,heq⟩ := he
  have hh := higher_local (m := 1) hS hz hv hr (fun _ => jet_smooth hv σ)
    (fun _ => hw) (fun _ => jet_shift_correction hv hk hr σ) (fun _ => hU)
    (fun _ => heq.symm)
  simp only [iteratedFDeriv_one_apply] at hh
  rw [hh]
  exact (readSource_bound _ _).trans (derivative_bound N z y hy)

def remainderConstant (m : ℕ) (M : ℕ → ℝ) (A : ℝ) : ℝ :=
  ∑ π ∈ properPartitions m, M π.length * A ^ π.length

theorem remainder_nonneg (m : ℕ) {M : ℕ → ℝ} (hM : ∀ j, 1 ≤ M j) (hA : 0 ≤ A) :
    0 ≤ remainderConstant m M A :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (zero_le_one.trans (hM _)) (pow_nonneg hA _)

theorem proper_norm (hS : MeasurableSet S) (hz : ‖z‖ < τ)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hr : Represents z v)
    (hE : E ∈ Icc (0:ℝ) 1) (hA : 0 ≤ A)
    (hc : ∀ n : ℕ, n < m → Controls S n v (A * E))
    {σ : Fin m → X} (hσ : UnitDirections σ) {π : OrderedFinpartition m}
    (hπ : π ∈ properPartitions m) {M : ℕ → ℝ}
    (hM₀ : ∀ j, 1 ≤ M j) (hM : ∀ j, ‖iteratedFDeriv ℝ j N z‖ ≤ M j) :
    ‖readSource S (chainTerm N (fun h => translateCorrection h z) 0 π σ)‖ ≤
      M π.length * A ^ π.length * E := by
  let ξ := fun i : Fin π.length => σ ∘ π.emb i
  have hξ (i) : UnitDirections (ξ i) := fun j => hσ _
  have he (i) : Extends S (jet (ξ i) v) (A * E) :=
    hc _ (partSize_lt hπ i) _ (hξ i)
  rw [chainTerm_apply, hr.shift_zero]
  have h := localized_norm hS hz hv hr (fun i => jet_smooth hv (ξ i))
    (fun i => jet_shift_correction hv hk hr (ξ i)) he
  refine le_trans h ?_
  rw [mul_pow,← mul_assoc]
  have hl := (mem_properPartitions π).mp hπ
  have hp := hE.1
  have hM' := zero_le_one.trans (hM₀ π.length)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hM _) (pow_nonneg hA _))
    (pow_le_of_le_one hp hE.2 (by omega)) (pow_nonneg hp _) (by positivity)

theorem source_local_estimate (hS : IsCompact S) (hs : S ⊆ closure (shellD : Set X))
    (hz : ‖z‖ < τ) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hr : Represents z v)
    (hu : ContDiff ℝ ∞ u) (he : u =ᶠ[𝓝ˢ S] nonlinear v)
    (hE : E ∈ Icc (0:ℝ) 1) (hA : 0 ≤ A)
    (hc : ∀ n : ℕ, n < m → Controls S n v (A * E))
    (hm : 0 < m) {σ : Fin m → X} (hσ : UnitDirections σ) (htop : Extends S (jet σ v) B)
    {M : ℕ → ℝ} (hM₀ : ∀ j, 1 ≤ M j) (hM : ∀ j, ‖iteratedFDeriv ℝ j N z‖ ≤ M j) :
    lpNorm (jet σ u) 2 (volume.restrict S) ≤
      ‖fderiv ℝ N z‖ * B + remainderConstant m M A * E := by
  let Z := fun h => translateCorrection h z
  have hZ : ContDiffAt ℝ ∞ Z 0 := smooth_shift_correction hv hk hr
  have h₀ : Z 0 = z := hr.shift_zero
  have hN : ContDiffAt ℝ ∞ N (Z 0) := N_smooth_at (by rwa [h₀])
  have hs' := chain_split hm
    (hN.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
    (hZ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
  rw [jet_source hS hs hz hv hk hr hu he σ]
  change ‖readSource S (iteratedFDeriv ℝ m (N ∘ Z) 0 σ)‖ ≤ _
  rw [hs',h₀]
  simp only [_root_.add_apply, _root_.sum_apply, map_add, map_sum]
  refine (norm_add_le _ _).trans (add_le_add (principal_norm hS.measurableSet hz hv hk hr σ htop) ?_)
  rw [remainderConstant,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun π hπ =>
    proper_norm hS.measurableSet hz hv hk hr hE hA hc hσ hπ hM₀ hM)

end Curvature.Extension.Classical.Interior
