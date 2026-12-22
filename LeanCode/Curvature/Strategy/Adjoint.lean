import Curvature.Strategy.Weak
import Curvature.Strategy.Arrays
import Curvature.Measure.Coarea.NullSetting.Smooth

/-!
# The adjoint of a frame derivative

For item (N4) of `st:strategyoftheproof:setting`. On smooth functions the formal adjoint is
`-e_μ v` plus a connection coefficient times `v`. Hence it maps compact smooth tests to
tests, and the pairings of a word of frame derivatives use smooth functions with the
original support.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

open Connection (sign)

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u})

/-- The divergence in the orthonormal frame. -/
theorem divergence_frame (Y : ∀ p : S.M, TangentSpace A₄ p) (p : S.M) :
    Coarea.divergence S.metric.toSmoothMetric Y p =
      ∑ α, sign α * S.g p (S.metric.vectorDerivative Y p (S.e α p)) (S.e α p) := by
  letI := tangent_finite A₄ p
  rw [Coarea.divergence,LinearMap.trace_eq_matrix_trace ℝ (S.frame p),Matrix.trace]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact S.setting.coord p _ α

/-- The zeroth order coefficient of the adjoint. -/
def adjCoeff (μ : Fin 4) (p : S.M) : ℝ := ∑ α, sign α * S.conn α μ α p

theorem adjCoeff_smooth (μ : Fin 4) : SmoothScalar A₄ (S.adjCoeff μ) :=
  SmoothScalar.sum Finset.univ fun α => (SmoothScalar.constant _).mul (S.conn_smooth α μ α)

/-- The adjoint on smooth functions. -/
theorem adj_eq {v : S.M → ℝ} (hv : SmoothScalar A₄ v) (μ : Fin 4) (p : S.M) :
    S.adj μ v p = -S.d μ v p + v p * S.adjCoeff μ p := by
  have hY : SmoothField A₄ (fun q => v q • S.e μ q) := Coarea.smooth_smul_field hv (S.smooth μ)
  have h (α : Fin 4) : S.g p (S.metric.vectorDerivative (fun q => v q • S.e μ q) p (S.e α p)) (S.e α p) =
      S.d α v p * (if μ = α then sign μ else 0) - v p * S.conn α μ α p := by
    have hp := S.metric.toSmoothMetric.pair_deriv hY (S.smooth α) p (S.e α p)
    have hf : (fun q => S.g q (v q • S.e μ q) (S.e α q)) =
        fun q => v q • (if μ = α then sign μ else 0) := funext fun q => by
      rw [map_smul,smul_apply,S.gram]
    have hd : mvfderiv A₄ (fun q => v q • (if μ = α then sign μ else 0)) p (S.e α p) =
        S.d α v p * (if μ = α then sign μ else 0) := by
      have hc := mvfderiv_mul (I := A₄) (hv.mdifferentiable p)
        (mdifferentiableAt_const (c := if μ = α then sign μ else 0))
      rw [mvfderiv_const,smul_zero,zero_add] at hc
      refine (congrArg (fun L => L (S.e α p)) hc).trans ?_
      exact mul_comm _ _
    have hs : S.g p (v p • S.e μ p) (S.metric.vectorDerivative (S.e α) p (S.e α p)) =
        v p * S.conn α μ α p := by
      rw [map_smul,smul_apply,smul_eq_mul,S.conn_eq]
      exact congrArg (v p * ·) (S.metric.symm p _ _)
    exact eq_sub_of_add_eq ((congrArg₂ (· + ·) rfl hs.symm).trans (hp.symm.trans (by
      exact (congrArg (fun f => mvfderiv A₄ f p (S.e α p)) hf).trans hd)))
  rw [adj,S.divergence_frame]
  simp only [h,adjCoeff,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  have h₁ : ∑ α, sign α * (S.d α v p * (if μ = α then sign μ else 0)) = S.d μ v p := by
    rw [Finset.sum_eq_single μ (fun α _ hα => by rw [if_neg hα.symm,mul_zero,mul_zero])
      (fun hα => absurd (Finset.mem_univ _) hα),if_pos rfl,mul_left_comm,Connection.sign_mul,mul_one]
  have h₂ : ∑ α, sign α * (v p * S.conn α μ α p) = ∑ α, v p * (sign α * S.conn α μ α p) :=
    Finset.sum_congr rfl fun α _ => mul_left_comm _ _ _
  rw [h₁,h₂,neg_sub,sub_eq_neg_add]

theorem adj_smooth {v : S.M → ℝ} (hv : SmoothScalar A₄ v) (μ : Fin 4) :
    SmoothScalar A₄ (S.adj μ v) := by
  rw [funext (S.adj_eq hv μ)]
  exact ((S.d_smooth hv μ).neg).add (hv.mul (S.adjCoeff_smooth μ))

theorem adj_zero {v : S.M → ℝ} (hv : SmoothScalar A₄ v) (μ : Fin 4) {p : S.M}
    (hp : p ∉ tsupport v) : S.adj μ v p = 0 := by
  have he : v =ᶠ[𝓝 p] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hp
  have hd : S.d μ v p = 0 := by
    have h := he.mfderiv_eq (I := A₄) (I' := 𝓘(ℝ,ℝ))
    refine (congrArg (fun L : TangentSpace A₄ p →L[ℝ] ℝ => L (S.e μ p)) h).trans ?_
    exact congrArg (fun L => L (S.e μ p)) (mvfderiv_const (I := A₄) (0:ℝ))
  rw [S.adj_eq hv,image_eq_zero_of_notMem_tsupport hp,hd,neg_zero,zero_mul,add_zero]

theorem adj_support {v : S.M → ℝ} (hv : SmoothScalar A₄ v) (μ : Fin 4) :
    tsupport (S.adj μ v) ⊆ tsupport v :=
  closure_minimal (fun _ hp => not_not.mp fun h => hp (S.adj_zero hv μ h)) (isClosed_tsupport v)

variable {S}

/-- The adjoint of a test is a test. -/
theorem Test.adj {s : ℝ} {v : S.M → ℝ} (hv : S.Test s v) (μ : Fin 4) : S.Test s (S.adj μ v) :=
  ⟨S.adj_smooth hv.smooth μ,hv.compact.of_isClosed_subset (isClosed_tsupport _)
    (S.adj_support hv.smooth μ),(S.adj_support hv.smooth μ).trans hv.support⟩

theorem Test.word {s : ℝ} (w : List (Fin 4)) : ∀ {v : S.M → ℝ}, S.Test s v →
    S.Test s (S.adjWord w v) := by
  induction w with
  | nil => exact fun hv => hv
  | cons μ w ih => exact fun hv => ih (hv.adj μ)

theorem Test.word_support {s : ℝ} (w : List (Fin 4)) : ∀ {v : S.M → ℝ}, S.Test s v →
    tsupport (S.adjWord w v) ⊆ tsupport v := by
  induction w with
  | nil => exact fun _ => Subset.rfl
  | cons μ w ih => exact fun hv => (ih (hv.adj μ)).trans (S.adj_support hv.smooth μ)

end Curvature.Strategy.Slab
