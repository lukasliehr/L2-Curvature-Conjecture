import Curvature.Strategy.Slab
import Curvature.DivCurl.Components.Norm
import Curvature.Bel.Reconstruction
import Curvature.Cartan.CurvatureSign.Raising

/-!
# Frame derivatives and arrays on a framed slab

Item (N1) of `st:strategyoftheproof:setting`. Finite families of scalar functions carry the
Euclidean length of their entries. The connection arrays count each skew pair of lowered
indices once. The curvature array has all four slots in the frame and its length is the
length for the positive observer metric.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open DivCurl (arrayNorm)
open Connection (sign)

local notation "A₄" => 𝓡∂ 4

/-- The independent lowered pairs `0 ≤ α < β ≤ 3`. -/
abbrev Pair := {a : Fin 4 × Fin 4 // a.1 < a.2}

namespace Slab

universe u
variable (S : Slab.{u}) {ι : Type*}

/-- The derivative of a scalar function along a frame vector. -/
def d (μ : Fin 4) (φ : S.M → ℝ) : S.M → ℝ := Connection.D A₄ (S.e μ) φ

theorem d_apply (μ : Fin 4) (φ : S.M → ℝ) (p : S.M) :
    S.d μ φ p = mvfderiv A₄ φ p (S.e μ p) := rfl

variable {S} in
theorem d_smooth {φ : S.M → ℝ} (h : SmoothScalar A₄ φ) (μ : Fin 4) : SmoothScalar A₄ (S.d μ φ) :=
  h.directional (S.smooth μ)

/-- The pointwise Euclidean length of a finite family. -/
def len [Fintype ι] (U : ι → S.M → ℝ) (p : S.M) : ℝ := arrayNorm fun a => U a p

theorem len_nonneg [Fintype ι] (U : ι → S.M → ℝ) (p : S.M) : 0 ≤ S.len U p :=
  DivCurl.arrayNorm_nonneg _

theorem len_sq [Fintype ι] (U : ι → S.M → ℝ) (p : S.M) : S.len U p ^ 2 = ∑ a, U a p ^ 2 :=
  DivCurl.arrayNorm_sq _

theorem entry_le [Fintype ι] (U : ι → S.M → ℝ) (a : ι) (p : S.M) : |U a p| ≤ S.len U p := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a => U a p ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a))

theorem len_unit (φ : S.M → ℝ) (p : S.M) : S.len (fun _ : Unit => φ) p = |φ p| :=
  DivCurl.arrayNorm_scalar _

theorem len_continuous [Fintype ι] {U : ι → S.M → ℝ} (h : ∀ a, Continuous (U a)) :
    Continuous (S.len U) :=
  (continuous_finsetSum _ fun a _ => (h a).pow 2).sqrt

theorem len_measurable [Fintype ι] {U : ι → S.M → ℝ} (h : ∀ a, Measurable (U a)) :
    Measurable (S.len U) :=
  (Finset.measurable_fun_sum _ fun a _ => (h a).pow_const 2).sqrt

/-- The spatial frame derivatives of a family, with the derivative index first. -/
def grad (U : ι → S.M → ℝ) : Fin 3 × ι → S.M → ℝ := fun a => S.d a.1.succ (U a.2)

/-- All four frame derivatives of a family. -/
def full (U : ι → S.M → ℝ) : Fin 4 × ι → S.M → ℝ := fun a => S.d a.1 (U a.2)

/-- The normal frame derivative of a family. -/
def time (U : ι → S.M → ℝ) : ι → S.M → ℝ := fun a => S.d 0 (U a)

/-- The full derivative consists of the normal and the spatial derivatives. -/
theorem full_sq [Fintype ι] (U : ι → S.M → ℝ) (p : S.M) :
    S.len (S.full U) p ^ 2 = S.len (S.time U) p ^ 2 + S.len (S.grad U) p ^ 2 := by
  rw [len_sq,len_sq,len_sq,Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  rfl

theorem grad_le [Fintype ι] (U : ι → S.M → ℝ) (p : S.M) : S.len (S.grad U) p ≤ S.len (S.full U) p :=
  le_of_sq_le_sq (by rw [S.full_sq]; exact le_add_of_nonneg_left (sq_nonneg _)) (S.len_nonneg _ _)

theorem time_le [Fintype ι] (U : ι → S.M → ℝ) (p : S.M) : S.len (S.time U) p ≤ S.len (S.full U) p :=
  le_of_sq_le_sq (by rw [S.full_sq]; exact le_add_of_nonneg_right (sq_nonneg _)) (S.len_nonneg _ _)

/-- The spatial connection. -/
def A : Fin 3 × Pair → S.M → ℝ := fun a => S.conn a.1.succ a.2.val.1 a.2.val.2

/-- The temporal connection. -/
def A₀ : Pair → S.M → ℝ := fun a => S.conn 0 a.val.1 a.val.2

/-- The full connection. -/
def conns : Fin 4 × Pair → S.M → ℝ := fun a => S.conn a.1 a.2.val.1 a.2.val.2

theorem conn_smooth (μ α β : Fin 4) : SmoothScalar A₄ (S.conn μ α β) :=
  (SmoothScalar.constant (sign α)).mul (S.setting.smooth_A μ α β)

/-- The connection is skew in the lowered pair. -/
theorem conn_skew (μ α β : Fin 4) (p : S.M) : S.conn μ α β p = -S.conn μ β α p :=
  S.setting.skew p _ α β

theorem conn_diag (μ α : Fin 4) (p : S.M) : S.conn μ α α p = 0 := by
  have h := S.conn_skew μ α α p
  linarith

/-- The boosts of the spatial connection are the second fundamental form. -/
theorem conn_boost (i j : Fin 3) (p : S.M) :
    S.conn i.succ 0 j.succ p = S.metric.toSmoothMetric.secondForm S.t p (S.e i.succ p) (S.e j.succ p) :=
  (S.setting.boost p _ j).2.2

/-- The boosts of the temporal connection are the logarithmic derivatives of the lapse. -/
theorem conn_lapse (i : Fin 3) (p : S.M) :
    S.conn 0 0 i.succ p = -S.d i.succ (fun q => Real.log (S.n q)) p ∧
      S.conn 0 0 i.succ p = -((S.n p)⁻¹ * S.d i.succ S.n p) := by
  have h₁ : S.conn 0 0 i.succ p = -S.d i.succ (fun q => Real.log (S.n q)) p := by
    have h := (S.setting.boost p (S.setting.e 0 p) i).2.2
    rw [S.setting.e_zero,S.setting.second_normal_left] at h
    have ha := S.setting.acceleration_log i p
    refine Eq.trans ?_ (congrArg Neg.neg ha)
    refine Eq.trans ?_ h
    rw [← S.setting.e_zero]
    rfl
  refine ⟨h₁,h₁.trans (congrArg Neg.neg ?_)⟩
  exact S.n_smooth.log_deriv p (S.n_pos p) _

/-- The curvature `g(e_α, R(e_γ,e_δ) e_β)` in the frame. -/
def R : Fin 4 × Fin 4 × Fin 4 × Fin 4 → S.M → ℝ := fun a p =>
  S.metric.toSmoothMetric.four p (S.e a.1 p) (S.e a.2.1 p) (S.e a.2.2.1 p) (S.e a.2.2.2 p)

/-- The curvature with a vector in its last slot. -/
def RL (p : S.M) (L : TangentSpace A₄ p) : Fin 4 × Fin 4 × Fin 4 → ℝ := fun a =>
  S.metric.toSmoothMetric.four p (S.e a.1 p) (S.e a.2.1 p) (S.e a.2.2 p) L

/-- The slot convention of the curvature array. -/
theorem R_operator (p : S.M) (x y u v : TangentSpace A₄ p) :
    S.metric.toSmoothMetric.four p x y u v = S.g p x (S.metric.toSmoothMetric.mixed p u v y) ∧
      S.metric.toSmoothMetric.four p x y u v = S.metric.toSmoothMetric.four p u v x y := by
  have h := S.metric.toSmoothMetric.pair_symmetry (p := p) x y u v
  exact ⟨by rw [h,SmoothMetric.lower_mixed,S.metric.symm],h⟩

/-- A vector in any of the four slots moves to the last slot with at most a sign. -/
theorem RL_slots (p : S.M) (L x y z : TangentSpace A₄ p) :
    S.metric.toSmoothMetric.four p x y L z = -S.metric.toSmoothMetric.four p x y z L ∧
    S.metric.toSmoothMetric.four p x L y z = S.metric.toSmoothMetric.four p y z x L ∧
    S.metric.toSmoothMetric.four p L x y z = -S.metric.toSmoothMetric.four p y z x L := by
  refine ⟨S.metric.toSmoothMetric.four_swap_last _ _ _ _,
    S.metric.toSmoothMetric.pair_symmetry _ _ _ _,?_⟩
  rw [S.metric.toSmoothMetric.four_swap_first,S.metric.toSmoothMetric.pair_symmetry]

/-- The frame is orthonormal for the positive observer metric. -/
theorem observer_frame (p : S.M) (α β : Fin 4) :
    S.g p (S.e α p) (S.e β p) + 2 * (S.g p (S.e 0 p) (S.e α p)) * (S.g p (S.e 0 p) (S.e β p)) =
      if α = β then 1 else 0 := by
  rw [S.gram,S.gram,S.gram]
  by_cases ha : α = 0
  · by_cases hb : β = 0
    · simp [ha,hb,sign]
      norm_num
    · simp [ha,Ne.symm hb]
  · simp [sign,ha,Ne.symm ha]

/-- The frame at a point, with the orientation it determines. -/
theorem tframe (p : S.M) :
    Bel.TFrame S.o (S.frame p).orientation (normal A₄ S.g S.t p) (S.frame p) where
  future := ⟨S.maximal.orientation_eq ▸ S.maximal.slab.normal_future p,normal_unit (S.maximal.timelike p)⟩
  head := S.first p
  frame := S.orthonormal p
  positive := rfl

/-- The curvature tensor has the entries of the array. -/
theorem R_entries (p : S.M) (a b c d : Fin 4) :
    Bel.entries (S.frame p) (S.metric.jetTensor 0 p) a b c d = S.R (a,b,c,d) p :=
  Cartan.curvature_entry S.metric.toSmoothMetric (S.frame p) a b c d

/-- The array computes the slab length of the curvature. -/
theorem R_length (p : S.M) : S.len S.R p = S.maximal.curvatureLength p := by
  have h := (S.tframe p).observer_four S.metric (S.metric.jetTensor 0 p)
  have h₀ : 0 ≤ S.maximal.curvatureLength p := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ (S.len_nonneg _ _) h₀).mp ?_
  rw [S.len_sq]
  refine Eq.trans ?_ h.symm
  simp only [Fintype.sum_prod_type,WeylArray.lengthSq,S.R_entries]

end Slab
end Curvature.Strategy
