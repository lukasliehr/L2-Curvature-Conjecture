import Curvature.Wave.Normal.Metric
import Curvature.Wave.Normal.Partials

/-!
# The first-order normal wave system and its matrix bounds

For `st:fd160-1:normal-system`. The blocks `A⁰ = diag(1,μ,h)`, `Aʲ` and B act on `(u,P,Q)`, with
the time derivative of μ taken within the interval. They are smooth up to the caps. The bounds
of μ and h give the mass and flux bounds, and Cauchy–Schwarz in the h-form gives the speed
`n√(g^{ij}ω_iω_j)` in every direction ω.
-/

open Matrix Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.Normal.NormalMetric

open CoordinateMetric (Mat)

variable {a b Λ : ℝ} (N : NormalMetric a b Λ)

/-- The coefficients `∂_i h^{ij}`. -/
def divh (j : Fin 3) (p : Point 3) : ℝ := ∑ i, dx (fun q => N.h q i j) i p

/-- The blocks of the first-order normal wave system. -/
def system : System 3 5 where
  A₀ p := euclideanOperator (mass (N.μ p) (N.h p))
  A j p := euclideanOperator (flux (N.h p j))
  B p := euclideanOperator (low (timeD a b N.μ p) fun j => N.divh j p)

theorem strip_part : strip a b = part a b (univ : Set (Point 3)) := (inter_univ _).symm

theorem smooth_time : ContDiffOn ℝ ∞ (timeD a b N.μ) (strip a b) := by
  have h := N.smooth_μ
  rw [strip_part] at h ⊢
  exact smooth_timeD N.lt isOpen_univ h

theorem smooth_divh (j : Fin 3) : ContDiffOn ℝ ∞ (N.divh j) (strip a b) := by
  refine ContDiffOn.sum fun i _ => ?_
  have h := N.smooth_h i j
  rw [strip_part] at h ⊢
  exact smooth_dx N.lt isOpen_univ h i

theorem smooth_A₀ : ContDiffOn ℝ ∞ N.system.A₀ (strip a b) := by
  refine smooth_operator fun i j => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> first
      | exact contDiffOn_const
      | exact N.smooth_μ
      | exact N.smooth_h _ _

theorem smooth_A (k : Fin 3) : ContDiffOn ℝ ∞ (N.system.A k) (strip a b) := by
  refine smooth_operator fun i j => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> first
      | exact contDiffOn_const
      | exact (N.smooth_h _ _).neg

theorem smooth_B : ContDiffOn ℝ ∞ N.system.B (strip a b) := by
  refine smooth_operator fun i j => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> first
      | exact contDiffOn_const
      | exact N.smooth_time
      | exact (N.smooth_divh _).neg

theorem selfAdjoint {q : ℕ} {A : Mat q} (h : A.IsSymm) : IsSelfAdjoint (euclideanOperator A) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => ?_
  change ⟪euclideanOperator A x,y⟫ = ⟪x,euclideanOperator A y⟫
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,star_trivial]
  change y.ofLp ⬝ᵥ A *ᵥ x.ofLp = (A *ᵥ y.ofLp) ⬝ᵥ x.ofLp
  rw [dotProduct_mulVec,← mulVec_transpose,h.eq]

theorem A_symm (j : Fin 3) (p : Point 3) : IsSelfAdjoint (N.system.A j p) := selfAdjoint flux_symm

section Bounds

variable {p : Point 3} (hp : p ∈ strip a b)
include hp

theorem A₀_symm : IsSelfAdjoint (N.system.A₀ p) := selfAdjoint (mass_symm (N.h_symm hp))

theorem h_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ N.h p *ᵥ v :=
  (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg N.pos.le _)) (sq_nonneg _)).trans
    (N.h_bounds hp (WithLp.toLp 2 v)).1

/-- The bounds `½Λ^{-5/2}I ≤ A⁰ ≤ 2Λ^{5/2}I`. -/
theorem coercive : N.system.CoerciveAt (1/2 * Λ ^ (-(5/2:ℝ))) (2 * Λ ^ (5/2:ℝ)) p := by
  intro U
  obtain ⟨h₁,h₂⟩ := N.μ_bounds hp
  obtain ⟨h₃,h₄⟩ := N.h_bounds hp (tail U)
  have hΛ := N.one_le
  have e₁ : Λ ^ (-(5/2:ℝ)) ≤ Λ ^ (-(3/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num)
  have e₂ : Λ ^ (-(5/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΛ (by norm_num)
  have e₃ : Λ ^ (3/2:ℝ) ≤ Λ ^ (5/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num)
  have e₄ : 1 ≤ Λ ^ (5/2:ℝ) := Real.one_le_rpow hΛ (by norm_num)
  have e₅ : 0 ≤ Λ ^ (-(5/2:ℝ)) := Real.rpow_nonneg N.pos.le _
  have hu := sq_nonneg (U 0)
  have hv := sq_nonneg (U 1)
  have hq := sq_nonneg ‖tail U‖
  change 1/2 * Λ ^ (-(5/2:ℝ)) * ‖U‖ ^ 2 ≤ ⟪U,euclideanOperator (mass (N.μ p) (N.h p)) U⟫ ∧
    ⟪U,euclideanOperator (mass (N.μ p) (N.h p)) U⟫ ≤ 2 * Λ ^ (5/2:ℝ) * ‖U‖ ^ 2
  rw [mass_form,norm_split]
  constructor
  · have k₁ : 1/2 * Λ ^ (-(5/2:ℝ)) * U 0 ^ 2 ≤ U 0 ^ 2 := mul_le_of_le_one_left hu (by linarith)
    have k₂ : 1/2 * Λ ^ (-(5/2:ℝ)) * U 1 ^ 2 ≤ N.μ p * U 1 ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hv
    linarith
  · have k₁ : U 0 ^ 2 ≤ 2 * Λ ^ (5/2:ℝ) * U 0 ^ 2 := le_mul_of_one_le_left hu (by linarith)
    have k₂ : N.μ p * U 1 ^ 2 ≤ 2 * Λ ^ (5/2:ℝ) * U 1 ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hv
    have k₃ : Λ ^ (5/2:ℝ) * ‖tail U‖ ^ 2 ≤ 2 * Λ ^ (5/2:ℝ) * ‖tail U‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hq
    linarith

/-- The bound `|Aʲ| ≤ Λ^{5/2}`. -/
theorem flux_bound (j : Fin 3) : ‖N.system.A j p‖ ≤ Λ ^ (5/2:ℝ) := by
  have hr : 0 ≤ Λ ^ (5/2:ℝ) := Real.rpow_nonneg N.pos.le _
  refine flux_norm hr ?_
  have h := row_bound (N.h_symm hp) (N.h_nonneg hp) hr (fun v => (N.h_bounds hp v).2)
    (EuclideanSpace.single j 1)
  rw [PiLp.norm_single,norm_one,mul_one] at h
  refine (le_of_eq ?_).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [euclideanOperator_apply]
  change _ = (N.h p *ᵥ (Pi.single j 1)) k ^ 2
  rw [Matrix.mulVec_single_one]
  exact congrArg (· ^ 2) ((N.h_symm hp).apply k j)

/-- The speed inequality in the direction ω with the bound `n√(g^{ij}ω_iω_j)`. -/
theorem speed (w : Eucl 3) (U : Eucl 5) : |∑ j, w j * ⟪U,N.system.A j p U⟫| ≤
    N.n p * √(w.ofLp ⬝ᵥ (N.g p)⁻¹ *ᵥ w.ofLp) * ⟪U,N.system.A₀ p U⟫ := by
  set s := N.n p * √(w.ofLp ⬝ᵥ (N.g p)⁻¹ *ᵥ w.ofLp)
  set c := w.ofLp ⬝ᵥ N.h p *ᵥ (tail U).ofLp
  have hn := N.n_pos hp
  have hg : 0 ≤ w.ofLp ⬝ᵥ (N.g p)⁻¹ *ᵥ w.ofLp :=
    (mul_nonneg (inv_nonneg.mpr N.pos.le) (sq_nonneg _)).trans (N.inverse_bounds hp w).1
  have hs : 0 ≤ s := mul_nonneg hn.le (Real.sqrt_nonneg _)
  have he : ∑ j, w j * ⟪U,N.system.A j p U⟫ = -(2 * (U 1 * c)) := by
    have h (j : Fin 3) : w j * ⟪U,N.system.A j p U⟫ =
        -(2 * U 1) * (w j * (N.h p *ᵥ (tail U).ofLp) j) := by
      change w j * ⟪U,euclideanOperator (flux (N.h p j)) U⟫ = _
      rw [flux_form]
      change _ = -(2 * U 1) * (w j * (N.h p j ⬝ᵥ (tail U).ofLp))
      ring
    rw [Finset.sum_congr rfl fun j _ => h j,← Finset.mul_sum]
    change -(2 * U 1) * c = _
    ring
  have hc : c ^ 2 ≤ s ^ 2 * N.μ p * ((tail U).ofLp ⬝ᵥ N.h p *ᵥ (tail U).ofLp) := by
    refine (form_cs (N.h_symm hp) (N.h_nonneg hp) w.ofLp (tail U).ofLp).trans_eq ?_
    rw [N.h_form,mul_pow,Real.sq_sqrt hg,μ]
    field_simp
  rw [he,abs_neg]
  refine (flux_speed hs (N.μ_pos hp).le (N.h_nonneg hp _) hc).trans
    (mul_le_mul_of_nonneg_left ?_ hs)
  change _ ≤ ⟪U,euclideanOperator (mass (N.μ p) (N.h p)) U⟫
  rw [mass_form]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A uniform bound of the directional speeds is a speed of the system. -/
theorem speedAt {c : ℝ} (h : ∀ w : Eucl 3, ‖w‖ = 1 →
    N.n p * √(w.ofLp ⬝ᵥ (N.g p)⁻¹ *ᵥ w.ofLp) ≤ c) : N.system.SpeedAt c p := by
  have hc : 0 ≤ c := (mul_nonneg (N.n_pos hp).le (Real.sqrt_nonneg _)).trans
    (h (EuclideanSpace.single 0 1) (by simp))
  refine ⟨hc,fun w hw U => (N.speed hp w U).trans (mul_le_mul_of_nonneg_right (h w hw) ?_)⟩
  exact (N.coercive hp).nonneg (mul_pos (by norm_num) (Real.rpow_pos_of_pos N.pos _)) U

/-- The speed `√Λ`, since `n ≤ 1`. -/
theorem speed_sqrt : N.system.SpeedAt √Λ p := by
  refine N.speedAt hp fun w hw => ?_
  refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) (N.lapse hp).2).trans
    (Real.sqrt_le_sqrt ?_)
  simpa [hw] using (N.inverse_bounds hp w).2

end Bounds
end Curvature.Wave.Normal.NormalMetric
