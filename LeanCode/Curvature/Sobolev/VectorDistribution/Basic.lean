import Curvature.Sobolev.Multinomial

/-!
# Vector distributions with the pointwise topology

The test space is the actual compactly supported smooth space. Membership
uses a finite order on each compact set, with the sum of supremum norms
of Cartesian partial derivatives. Evaluation carries the product topology.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Sobolev.VectorDistribution

abbrev Test (d : ℕ) (𝕜 : Type*) [RCLike 𝕜] :=
  𝓓((⊤ : TopologicalSpace.Opens (Domain d)), 𝕜)

variable {d : ℕ} {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def testSup (φ : Test d 𝕜) : ℝ := ⨆ x, ‖φ x‖

theorem le_testSup (φ : Test d 𝕜) (x : Domain d) : ‖φ x‖ ≤ testSup φ := by
  obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  exact le_ciSup (f := fun x ↦ ‖φ x‖) ⟨C,forall_mem_range.mpr hC⟩ x

theorem testSup_nonneg (φ : Test d 𝕜) : 0 ≤ testSup φ :=
  (norm_nonneg _).trans (le_testSup φ 0)

def testSize (k : ℕ) (φ : Test d 𝕜) :=
  ∑ α ∈ indices d k, testSup (testD (coordinateDirections α) φ)

theorem testSize_nonneg (k : ℕ) (φ : Test d 𝕜) : 0 ≤ testSize k φ :=
  Finset.sum_nonneg fun _ _ ↦ testSup_nonneg _

theorem testSize_mono {k l : ℕ} (h : k ≤ l) (φ : Test d 𝕜) : testSize k φ ≤ testSize l φ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ ha ↦ mem_indices.mpr ((mem_indices.mp ha).trans h))
    fun _ _ _ ↦ testSup_nonneg _

theorem testSup_le (φ : Test d 𝕜) (k : ℕ) : testSup φ ≤ testSize k φ := by
  have hh : (0 : MultiIndex d) ∈ indices d k := by simp
  simpa only [coordinateDirections_zero, testD_nil] using!
    Finset.single_le_sum (f := fun α ↦ testSup (testD (coordinateDirections α) φ))
      (fun _ _ ↦ testSup_nonneg _) hh

theorem testD_support (vs : List (Domain d)) (φ : Test d 𝕜) :
    tsupport (testD vs φ) ⊆ tsupport φ := by
  induction vs with
  | nil => exact Subset.rfl
  | cons v vs ih =>
    rw [show ⇑(testD (v::vs) φ) = fun x ↦ fderiv ℝ (testD vs φ) x v from
      funext (testD_cons v vs φ)]
    exact (tsupport_fderiv_apply_subset ℝ v).trans ih

def BoundedOnCompacts (u : Test d 𝕜 → E) : Prop :=
  ∀ K : Set (Domain d), IsCompact K → ∃ A : ℝ, 0 ≤ A ∧ ∃ k : ℕ,
    ∀ φ : Test d 𝕜, tsupport φ ⊆ K → ‖u φ‖ ≤ A * testSize k φ

structure IsDistribution (u : Test d 𝕜 → E) : Prop where
  add : ∀ φ ψ, u (φ + ψ) = u φ + u ψ
  smul : ∀ c : 𝕜, ∀ φ, u (c • φ) = c • u φ
  bound : BoundedOnCompacts u

variable (𝕜 d E)

/-- The submodule topology is precisely the topology of pointwise convergence. -/
def space : Submodule 𝕜 (Test d 𝕜 → E) where
  carrier := {u | IsDistribution u}
  zero_mem' := by
    refine ⟨by simp, by simp, fun K _ ↦ ⟨0,le_rfl,0,fun _ _ ↦ ?_⟩⟩
    simp
  add_mem' := by
    intro u v hu hv
    refine ⟨fun φ ψ ↦ ?_, fun c φ ↦ ?_, fun K hK ↦ ?_⟩
    · simp only [Pi.add_apply, hu.add, hv.add]
      abel
    · simp only [Pi.add_apply, hu.smul, hv.smul, smul_add]
    · obtain ⟨A,hA,k,hk⟩ := hu.bound K hK
      obtain ⟨B,hB,l,hl⟩ := hv.bound K hK
      refine ⟨A+B,add_nonneg hA hB,max k l,fun φ hs ↦ ?_⟩
      rw [Pi.add_apply, add_mul]
      exact (norm_add_le _ _).trans (add_le_add
        ((hk φ hs).trans (mul_le_mul_of_nonneg_left (testSize_mono (le_max_left _ _) φ) hA))
        ((hl φ hs).trans (mul_le_mul_of_nonneg_left (testSize_mono (le_max_right _ _) φ) hB)))
  smul_mem' := by
    intro c u hu
    refine ⟨fun φ ψ ↦ ?_, fun a φ ↦ ?_, fun K hK ↦ ?_⟩
    · simp only [Pi.smul_apply,hu.add,smul_add]
    · simp only [Pi.smul_apply,hu.smul,smul_comm c a]
    · obtain ⟨A,hA,k,hk⟩ := hu.bound K hK
      refine ⟨‖c‖*A,by positivity,k,fun φ hs ↦ ?_⟩
      rw [Pi.smul_apply,norm_smul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hk _ hs) (norm_nonneg _)

abbrev Space := ↥(space d 𝕜 E)

theorem hausdorff : T2Space (Space d 𝕜 E) := inferInstance

theorem vector_topology : ContinuousAdd (Space d 𝕜 E) ∧ ContinuousSMul 𝕜 (Space d 𝕜 E) :=
  ⟨inferInstance,inferInstance⟩

variable {𝕜 d E}

theorem continuous_eval (φ : Test d 𝕜) : Continuous (fun u : Space d 𝕜 E ↦ u.val φ) :=
  (continuous_apply φ).comp continuous_subtype_val

theorem continuous_iff {X : Type*} [TopologicalSpace X] {i : X → Space d 𝕜 E} :
    Continuous i ↔ ∀ φ, Continuous (fun x ↦ (i x).val φ) :=
  continuous_induced_rng.trans continuous_pi_iff

/-- Part (c) works for any continuous maps, including the two embeddings. -/
theorem closed_agreement {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {i : X → Space d 𝕜 E} {j : Y → Space d 𝕜 E} (hi : Continuous i) (hj : Continuous j) :
    IsClosed {z : X × Y | i z.1 = j z.2} :=
  isClosed_eq (hi.comp continuous_fst) (hj.comp continuous_snd)

end Curvature.Sobolev.VectorDistribution
