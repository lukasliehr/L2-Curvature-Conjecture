import Curvature.Sobolev.VectorDistribution.Integral
import Curvature.Sobolev.Compatibility
import Curvature.Sobolev.RealSobolev

/-!
# Complex Sobolev classes as vector distributions

The compact test estimate starts with the Schwartz seminorm bound at
the opposite order. Restriction to compactly supported tests remains
injective by density in the Schwartz topology.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap

namespace Curvature.Sobolev.VectorDistribution

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def schwartz : Test d ℂ →ₗ[ℂ] 𝓢(Domain d, ℂ) where
  toFun φ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  map_add' φ ψ := by ext; rfl
  map_smul' c φ := by ext; rfl

theorem schwartz_apply (φ : Test d ℂ) (x : Domain d) : schwartz φ x = φ x := rfl

def evaluate (s : ℝ) (φ : Test d ℂ) : Hs s d E →L[ℂ] E :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) E (schwartz φ)).comp (Hs.action s)

theorem evaluate_apply (s : ℝ) (φ : Test d ℂ) (u : Hs s d E) :
    evaluate s φ u = Hs.action s u (schwartz φ) := rfl

private theorem weighted_test_le {R : ℝ} (hR : 0 < R) (φ : Test d ℂ)
    (hs : ∀ x ∈ tsupport φ, ‖x‖ < R) (α : MultiIndex d) :
    (⨆ x, (1 + ‖x‖) ^ d * ‖directional (coordinateDirections α) (schwartz φ) x‖) ≤
      (1+R)^d * testSup (testD (coordinateDirections α) φ) := by
  change (⨆ x, (1 + ‖x‖) ^ d * ‖directional (coordinateDirections α) φ x‖) ≤ _
  rw [directional_testD]
  apply ciSup_le
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (hs x hx).le _) _) (le_testSup _ _) (norm_nonneg _) (by positivity)
  · rw [image_eq_zero_of_notMem_tsupport (mt (@testD_support _ _ _ _ φ x) hx),
      norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (testSup_nonneg _)

variable [NeZero d]

theorem evaluate_bound (s : ℝ) (u : Hs s d E) :
    BoundedOnCompacts (fun φ ↦ evaluate s φ u) := by
  intro K hK
  obtain ⟨R,hR,hr⟩ := hK.isBounded.exists_pos_norm_lt
  obtain ⟨k,hk⟩ := exists_nat_ge (-s)
  have hc : 0 ≤ ((d : ℝ) + 1) ^ ((k : ℝ) / 2) * testConstant d := by
    unfold testConstant
    positivity
  refine ⟨‖u‖ * (((d : ℝ) + 1) ^ ((k : ℝ) / 2) * testConstant d) * (1+R)^d,
    mul_nonneg (mul_nonneg (norm_nonneg _) hc) (by positivity),k,fun φ hs ↦ ?_⟩
  apply (Hs.action_norm_le u (schwartz φ)).trans
  apply (mul_le_mul_of_nonneg_left (Hs.test_seminorm_bound (schwartz φ) hk) (norm_nonneg _)).trans
  conv_rhs => rw [mul_assoc, mul_assoc ‖u‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hc
  rw [testSize,Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ ↦ weighted_test_le hR φ (fun x hx ↦ hr _ (hs hx)) α

theorem evaluate_distribution (s : ℝ) (u : Hs s d E) :
    IsDistribution (fun φ ↦ evaluate s φ u) := by
  refine ⟨fun φ ψ ↦ ?_,fun c φ ↦ ?_,evaluate_bound s u⟩
  · simp only [evaluate_apply,map_add]
  · simp only [evaluate_apply,map_smul]

def complexInjection (s : ℝ) : Hs s d E →L[ℂ] Space d ℂ E :=
  (ContinuousLinearMap.pi (fun φ ↦ evaluate s φ)).codRestrict _ (evaluate_distribution s)

theorem complexInjection_apply (s : ℝ) (u : Hs s d E) (φ : Test d ℂ) :
    (complexInjection s u).val φ = Hs.action s u (schwartz φ) := rfl

theorem complexInjection_injective (s : ℝ) :
    Function.Injective (complexInjection (d := d) (E := E) s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply Hs.action_separates
  intro ψ
  have hh : IsClosed {φ | Hs.action s u φ = 0} :=
    isClosed_eq (Hs.action s u).continuous continuous_const
  refine closure_minimal ?_ hh (dense_compact_schwartz ψ)
  intro φ hφ
  let t : Test d ℂ := ⟨φ,φ.smooth ⊤,hφ,subset_univ _⟩
  have he : schwartz t = φ := by ext; rfl
  change Hs.action s u φ = 0
  rw [← he, ← complexInjection_apply, hu]
  rfl

theorem complexInjection_physical {s : ℝ} (hs : 0 ≤ s) (u : Hs s d E) :
    complexInjection s u =
      L1Loc.injection (L1Loc.ofFunction ℂ
        ((Lp.memLp (Hs.physical hs u)).locallyIntegrable (by norm_num))) := by
  refine Subtype.ext (funext fun φ ↦ ?_)
  rw [complexInjection_apply,L1Loc.injection_ofFunction,Hs.action_physical hs]
  rfl

end Curvature.Sobolev.VectorDistribution
