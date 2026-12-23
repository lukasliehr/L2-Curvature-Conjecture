import Curvature.Optical.ScreenRules.Multipliers
import Curvature.Sobolev.VectorDistribution.Basic
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Distributional coordinate rules

Lemma `st:fm113-1:distribution-rules`. A distribution on an open set is a
continuous linear functional on the real or complex tests. By
`continuous_iff_bounds` these are exactly the linear maps with a finite order
bound on each compact support. The derivative and the product with a smooth
function are the transposes of the operations on tests, so both rules follow
from the symmetry of second derivatives and from the product rule of a test.
Values in a normed space include finite arrays, and the operations act on
each component.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv
noncomputable section

namespace Curvature.Optical.ScreenRules

open Sobolev

section Rules

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Opens V}
    {𝕜 : Type*} [RCLike 𝕜] {a : V → 𝕜} {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of a distribution, `(∂_v u)(φ) = -u(∂_v φ)`. -/
def distD (v : V) (u : 𝓓(Ω, 𝕜) →L[𝕜] E) : 𝓓(Ω, 𝕜) →L[𝕜] E :=
  -(u.comp (TestFunction.lineDerivCLM 𝕜 v))

@[simp] theorem distD_apply (v : V) (u : 𝓓(Ω, 𝕜) →L[𝕜] E) (φ : 𝓓(Ω, 𝕜)) :
    distD v u φ = -u (∂_{v} φ : 𝓓(Ω, 𝕜)) := rfl

/-- On real tests this is the library derivative of a distribution. -/
theorem distD_real [NormedSpace ℝ E] (v : V) (T : 𝓓'(Ω, E)) (φ : 𝓓(Ω, ℝ)) :
    distD v (T : 𝓓(Ω, ℝ) →L[ℝ] E) φ = (∂_{v} T : 𝓓'(Ω, E)) φ := by
  rw [Distribution.lineDerivOp_apply_apply]
  exact (map_neg T _).symm

theorem distD_comm (v w : V) (u : 𝓓(Ω, 𝕜) →L[𝕜] E) :
    distD v (distD w u) = distD w (distD v u) := by
  ext φ
  rw [distD_apply,distD_apply,distD_apply,distD_apply,partial_comm]

variable [FiniteDimensional ℝ V]

/-- The product with a smooth function, `(a u)(φ) = u(a φ)`. -/
def distMul (ha : ContDiffOn ℝ ∞ a Ω) (u : 𝓓(Ω, 𝕜) →L[𝕜] E) : 𝓓(Ω, 𝕜) →L[𝕜] E :=
  u.comp (timesCLM ha)

@[simp] theorem distMul_apply (ha : ContDiffOn ℝ ∞ a Ω) (u : 𝓓(Ω, 𝕜) →L[𝕜] E) (φ : 𝓓(Ω, 𝕜)) :
    distMul ha u φ = u (times ha φ) := rfl

/-- On real tests this is the product used for functions in `st:fm160-1:weak-calculus`. -/
theorem distMul_real [NormedSpace ℝ E] {b : V → ℝ} (hb : ContDiffOn ℝ ∞ b Ω) (T : 𝓓'(Ω, E))
    (φ : 𝓓(Ω, ℝ)) :
    distMul hb (T : 𝓓(Ω, ℝ) →L[ℝ] E) φ = Restart.Completed.mulDist hb T φ := rfl

theorem distD_mul (ha : ContDiffOn ℝ ∞ a Ω) (v : V) (u : 𝓓(Ω, 𝕜) →L[𝕜] E) :
    distD v (distMul ha u) = distMul ha (distD v u) + distMul (smooth_partial ha v) u := by
  ext φ
  change -u (times ha (∂_{v} φ : 𝓓(Ω, 𝕜))) =
    -u (∂_{v} (times ha φ) : 𝓓(Ω, 𝕜)) + u (times (smooth_partial ha v) φ)
  rw [partial_times,map_add]
  abel

/-- Both operations commute with every continuous linear map of the values. -/
theorem dist_postcomp (A : E →L[𝕜] F) (ha : ContDiffOn ℝ ∞ a Ω) (v : V)
    (u : 𝓓(Ω, 𝕜) →L[𝕜] E) :
    A.comp (distD v u) = distD v (A.comp u) ∧ A.comp (distMul ha u) = distMul ha (A.comp u) :=
  ⟨ContinuousLinearMap.ext fun _ => map_neg A _,rfl⟩

end Rules

section Coordinates

variable {m : ℕ} {Ω : Opens (Domain m)} {𝕜 : Type*} [RCLike 𝕜] {a : Domain m → 𝕜}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The coordinate rules for a scalar distribution on an open subset of `ℝᵐ`. -/
theorem distribution_rules (ha : ContDiffOn ℝ ∞ a Ω) (u : 𝓓(Ω, 𝕜) →L[𝕜] 𝕜) (i j : Fin m) :
    distD (axis i) (distD (axis j) u) = distD (axis j) (distD (axis i) u) ∧
      distD (axis i) (distMul ha u) =
        distMul ha (distD (axis i) u) + distMul (smooth_partial ha (axis i)) u :=
  ⟨distD_comm _ _ u,distD_mul ha _ u⟩

/-- The same rules for a finite array, written as a distribution with values in the arrays.
The operations act on each component. -/
theorem array_rules {ι : Type*} [Fintype ι] (ha : ContDiffOn ℝ ∞ a Ω)
    (u : ι → 𝓓(Ω, 𝕜) →L[𝕜] 𝕜) (i j : Fin m) :
    distD (axis i) (.pi u) = .pi (fun I => distD (axis i) (u I)) ∧
    distMul ha (.pi u) = .pi (fun I => distMul ha (u I)) ∧
    distD (axis i) (distD (axis j) (.pi u)) = distD (axis j) (distD (axis i) (.pi u)) ∧
      distD (axis i) (distMul ha (.pi u)) =
        distMul ha (distD (axis i) (.pi u)) + distMul (smooth_partial ha (axis i)) (.pi u) :=
  ⟨rfl,rfl,distD_comm _ _ _,distD_mul ha _ _⟩

/-- The sum `∑_{|α| ≤ k} sup |D^α φ|` of the defining bounds. -/
def testSum (k : ℕ) (φ : 𝓓(Ω, 𝕜)) : ℝ :=
  ∑ α ∈ indices m k, ⨆ x, ‖testD (coordinateDirections α) φ x‖

theorem le_sup_test (φ : 𝓓(Ω, 𝕜)) (x : Domain m) : ‖φ x‖ ≤ ⨆ y, ‖φ y‖ := by
  obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  exact le_ciSup (f := fun y ↦ ‖φ y‖) ⟨C,forall_mem_range.mpr hC⟩ x

theorem sup_test_nonneg (φ : 𝓓(Ω, 𝕜)) : 0 ≤ ⨆ y, ‖φ y‖ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem testSum_nonneg (k : ℕ) (φ : 𝓓(Ω, 𝕜)) : 0 ≤ testSum k φ :=
  Finset.sum_nonneg fun _ _ => sup_test_nonneg _

theorem iterated_le_testSum {i k : ℕ} (hi : i ≤ k) (φ : 𝓓(Ω, 𝕜)) (x : Domain m) :
    ‖iteratedFDeriv ℝ i φ x‖ ≤ (m:ℝ) ^ i * testSum k φ := by
  refine (opNorm_le_sum_coords _).trans ?_
  calc
    _ ≤ ∑ _ : Fin i → Fin m, testSum k φ := Finset.sum_le_sum fun σ _ => ?_
    _ = _ := by simp
  rw [iteratedFDeriv_coords φ.contDiff,directional_testD]
  refine (le_sup_test _ x).trans (Finset.single_le_sum
    (f := fun α => ⨆ y, ‖testD (coordinateDirections α) φ y‖) (fun _ _ => sup_test_nonneg _)
    (mem_indices.mpr ?_))
  have h : (∑ j, multiplicity (List.ofFn σ) j) = i := by
    rw [← coordinateDirections_length,← (coordinateDirections_perm (List.ofFn σ)).length_eq]
    simp
  exact h.trans_le hi

theorem partial_le_iterated (α : MultiIndex m) (φ : 𝓓(Ω, 𝕜)) (x : Domain m) :
    ‖testD (coordinateDirections α) φ x‖ ≤ ‖iteratedFDeriv ℝ (∑ j, α j) φ x‖ := by
  let vs := coordinateDirections α
  have hd : ContDiffOn ℝ vs.length φ univ :=
    (φ.contDiff.of_le (by exact_mod_cast (le_top : (vs.length : ℕ∞) ≤ ⊤))).contDiffOn
  have he := directional_eq_iteratedFDeriv isOpen_univ hd le_rfl vs.get (mem_univ x)
  rw [List.ofFn_get] at he
  have hn (i : Fin vs.length) : ‖vs.get i‖ = 1 := by
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (vs.get_mem i)
    rw [(List.mem_replicate.mp hj).2]
    exact norm_axis j
  rw [← directional_testD]
  change ‖directional vs φ x‖ ≤ _
  rw [he,show (∑ j, α j) = vs.length from (coordinateDirections_length α).symm]
  simpa only [hn,Finset.prod_const_one,mul_one] using
    (iteratedFDeriv ℝ vs.length φ x).le_opNorm vs.get

/-- A linear functional on tests is a distribution exactly when each compact subset of the open
set has a bound of finite order for the tests supported there. -/
theorem continuous_iff_bounds (u : 𝓓(Ω, 𝕜) →ₗ[𝕜] E) :
    Continuous u ↔ ∀ K : Set (Domain m), IsCompact K → K ⊆ Ω → ∃ A : ℝ, 0 ≤ A ∧ ∃ k : ℕ,
      ∀ φ : 𝓓(Ω, 𝕜), tsupport φ ⊆ K → ‖u φ‖ ≤ A * testSum k φ := by
  constructor
  · intro hu K hK h
    let T : 𝓓_{(⟨K,hK⟩ : Compacts (Domain m))}(Domain m, 𝕜) →L[𝕜] E :=
      (⟨u,hu⟩ : 𝓓(Ω, 𝕜) →L[𝕜] E).comp (TestFunction.ofSupportedInCLM 𝕜 h)
    obtain ⟨s,C,_,hC⟩ := Seminorm.bound_of_continuous
      (ContDiffMapSupportedIn.withSeminorms 𝕜 (Domain m) 𝕜 ⊤ ⟨K,hK⟩)
      ((normSeminorm 𝕜 E).comp T.toLinearMap) (continuous_norm.comp T.continuous)
    refine ⟨C * ∑ i ∈ s, (m:ℝ) ^ i,by positivity,s.sup id,fun φ hφ => ?_⟩
    let ψ : 𝓓_{(⟨K,hK⟩ : Compacts (Domain m))}(Domain m, 𝕜) :=
      .of_support_subset φ.contDiff (subset_closure.trans hφ)
    have he : T ψ = u φ := congrArg u (TestFunction.ext fun _ => rfl)
    have hh : ‖T ψ‖ ≤ C * (s.sup (ContDiffMapSupportedIn.seminorm 𝕜 (Domain m) 𝕜 ⊤ ⟨K,hK⟩)) ψ :=
      hC ψ
    rw [← he]
    refine hh.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le
      (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (testSum_nonneg _ φ)) fun i hi => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun i => (m:ℝ) ^ i) (fun _ _ => by positivity) hi) (testSum_nonneg _ φ))
    rw [ContDiffMapSupportedIn.seminorm_top_le_iff 𝕜
      (mul_nonneg (by positivity) (testSum_nonneg _ φ))]
    exact fun x _ => iterated_le_testSum (Finset.le_sup (f := id) hi) φ x
  · intro h
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    haveI : IsScalarTower ℝ 𝕜 E := ⟨fun r z x => by
      change (r • z) • x = (algebraMap ℝ 𝕜 r) • z • x
      rw [Algebra.smul_def,mul_smul]⟩
    rw [TestFunction.continuous_iff_continuous_comp]
    intro K hK
    obtain ⟨A,hA,k,hb⟩ := h K K.isCompact hK
    change Continuous (u ∘ₗ (TestFunction.ofSupportedInCLM 𝕜 hK).toLinearMap)
    refine WithSeminorms.continuous_of_isBounded
      (ContDiffMapSupportedIn.withSeminorms 𝕜 (Domain m) 𝕜 ⊤ K) (norm_withSeminorms 𝕜 E) _
      (.of_real fun _ => ⟨Finset.range (k + 1),A * (indices m k).card,fun ψ => ?_⟩)
    refine (hb (TestFunction.ofSupportedIn hK ψ) (ψ.tsupport_subset)).trans ?_
    change _ ≤ (A * (indices m k).card) *
      ((Finset.range (k + 1)).sup (ContDiffMapSupportedIn.seminorm 𝕜 (Domain m) 𝕜 ⊤ K)) ψ
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun α hα => ciSup_le fun x => ?_
    refine (partial_le_iterated α _ x).trans ?_
    refine le_trans (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top 𝕜
      (f := ψ) (x := x)) ?_
    exact Seminorm.le_finset_sup_apply (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (mem_indices.mp hα)))

end Coordinates

end Curvature.Optical.ScreenRules
