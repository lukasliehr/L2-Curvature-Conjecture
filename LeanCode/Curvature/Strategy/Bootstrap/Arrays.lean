import Curvature.Strategy.Restrict.Small
import Curvature.Strategy.Bel

/-!
# The arrays of the bootstrap quantities

Definition `st:strategyoftheproof:bootstrap`. Each product is the displayed contraction in
the frame. The lowered pairs of the two factors are independent of each other and free
spatial indices are labels, so the lengths are square sums over all displayed indices.
Restriction of the slab to an earlier final time does not change the arrays.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u}) {ι κ : Type*}

/-- The contraction `∑ⱼ (Aⱼ)_{αβ} G_{j,a}` of the spatial connection with an array. -/
def contract (G : Fin 3 × ι → S.M → ℝ) : Pair × ι → S.M → ℝ :=
  fun a p => ∑ j : Fin 3, S.A (j,a.1) p * G (j,a.2) p

/-- The contraction `∑ⱼ R(e_α,e_β,e_j,e₀) G_{j,a}` of the curvature with an array. -/
def contractR (G : Fin 3 × ι → S.M → ℝ) : (Fin 4 × Fin 4) × ι → S.M → ℝ :=
  fun a p => ∑ j : Fin 3, S.R (a.1.1,a.1.2,j.succ,0) p * G (j,a.2) p

/-- `A^j ∂_j A`. -/
def transportA : Pair × (Fin 3 × Pair) → S.M → ℝ := S.contract (S.grad S.A)

/-- `A_j ∂^j φ` for a scalar function. -/
def transportScalar (φ : S.M → ℝ) : Pair × Unit → S.M → ℝ := S.contract (S.grad fun _ : Unit => φ)

/-- The null form `Q_ij(φ,ψ) = ∂_i φ ∂_j ψ - ∂_j φ ∂_i ψ`. -/
def nullForm (i j : Fin 3) (φ ψ : S.M → ℝ) (p : S.M) : ℝ :=
  S.d i.succ φ p * S.d j.succ ψ p - S.d j.succ φ p * S.d i.succ ψ p

/-- `Q_ij(A,A)` with independent labels in the two factors. -/
def nullA : (Fin 3 × Fin 3) × (Fin 3 × Pair) × (Fin 3 × Pair) → S.M → ℝ :=
  fun a => S.nullForm a.1.1 a.1.2 (S.A a.2.1) (S.A a.2.2)

/-- `∂(A^l) ∂_l(A)`, the entry with labels `j,i` being `∑ₗ ∂_j (A_l)_{αβ} ∂_l (A_i)_{γδ}`. -/
def crossA : (Fin 3 × Fin 3) × Pair × Pair → S.M → ℝ :=
  fun a p => ∑ l : Fin 3, S.d a.1.1.succ (S.A (l,a.2.1)) p * S.d l.succ (S.A (a.1.2,a.2.2)) p

/-- The scalar `∑ Q(e_i,e_j,e₀,e₀) k^{ij}`. -/
def trilinear (p : S.M) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, Bel.entries (S.frame p) (S.Q p) i.succ j.succ 0 0 * S.conn i.succ 0 j.succ p

/-- The number of entries of the two arrays tested by duality. -/
theorem card_dual : Fintype.card ((Fin 3 × Fin 3) × (Fin 3 × Pair) × (Fin 3 × Pair)) = 36 * 3 ^ 4 ∧
    Fintype.card ((Fin 3 × Fin 3) × Pair × Pair) = 36 * 3 ^ 2 := by
  have h : Fintype.card Pair = 6 := by decide
  simp only [Fintype.card_prod,Fintype.card_fin,h]
  exact ⟨rfl,rfl⟩

theorem A_smooth (a : Fin 3 × Pair) : SmoothScalar A₄ (S.A a) := S.conn_smooth _ _ _

theorem A₀_smooth (a : Pair) : SmoothScalar A₄ (S.A₀ a) := S.conn_smooth _ _ _

variable {S}

theorem grad_smooth {U : ι → S.M → ℝ} (h : ∀ a, SmoothScalar A₄ (U a)) (a : Fin 3 × ι) :
    SmoothScalar A₄ (S.grad U a) := d_smooth (h _) _

theorem full_smooth {U : ι → S.M → ℝ} (h : ∀ a, SmoothScalar A₄ (U a)) (a : Fin 4 × ι) :
    SmoothScalar A₄ (S.full U a) := d_smooth (h _) _

theorem time_smooth {U : ι → S.M → ℝ} (h : ∀ a, SmoothScalar A₄ (U a)) (a : ι) :
    SmoothScalar A₄ (S.time U a) := d_smooth (h _) _

theorem contract_smooth {G : Fin 3 × ι → S.M → ℝ} (h : ∀ a, SmoothScalar A₄ (G a)) (a : Pair × ι) :
    SmoothScalar A₄ (S.contract G a) :=
  SmoothScalar.sum Finset.univ fun _ => (S.A_smooth _).mul (h _)

variable (S)

theorem nullA_smooth (a : (Fin 3 × Fin 3) × (Fin 3 × Pair) × (Fin 3 × Pair)) :
    SmoothScalar A₄ (S.nullA a) :=
  ((d_smooth (S.A_smooth _) _).mul (d_smooth (S.A_smooth _) _)).sub
    ((d_smooth (S.A_smooth _) _).mul (d_smooth (S.A_smooth _) _))

theorem crossA_smooth (a : (Fin 3 × Fin 3) × Pair × Pair) : SmoothScalar A₄ (S.crossA a) :=
  SmoothScalar.sum Finset.univ fun _ => (d_smooth (S.A_smooth _) _).mul (d_smooth (S.A_smooth _) _)

section Restrict

variable {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

theorem restrict_R (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    (S.restrict h₀ hs).R a = S.R a ∘ S.inc h₀ hs := by
  funext p
  have h := (S.restrict h₀ hs).metric.toSmoothMetric.jet_map S.metric.toSmoothMetric
    ((S.inc_smooth h₀ hs).mdifferentiable (by simp)) (S.inc_extensions h₀ hs) rfl
    (S.inc_metric h₀ hs) 0 p ![(S.restrict h₀ hs).e a.1 p,(S.restrict h₀ hs).e a.2.1 p,
      (S.restrict h₀ hs).e a.2.2.1 p,(S.restrict h₀ hs).e a.2.2.2 p]
  refine h.trans (congrArg (S.metric.toSmoothMetric.jet 0 (S.inc h₀ hs p)) (funext fun i => ?_))
  fin_cases i
  · exact S.inc_frame h₀ hs a.1 p
  · exact S.inc_frame h₀ hs a.2.1 p
  · exact S.inc_frame h₀ hs a.2.2.1 p
  · exact S.inc_frame h₀ hs a.2.2.2 p

theorem restrict_dualR (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    (S.restrict h₀ hs).dualR a = S.dualR a ∘ S.inc h₀ hs := by
  funext p
  obtain ⟨a,b,c,d⟩ := a
  rw [Function.comp_apply,dualR_apply,dualR_apply]
  refine congrArg (1/2 * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (_ * ·) (congrFun (S.restrict_R h₀ hs (i,j,c,d)) p)

variable {S}

theorem restrict_grad {U : ι → S.M → ℝ} (h : ∀ a, SmoothScalar A₄ (U a)) (a : Fin 3 × ι) :
    (S.restrict h₀ hs).grad (fun a => U a ∘ S.inc h₀ hs) a = S.grad U a ∘ S.inc h₀ hs :=
  funext fun p => restrict_d h₀ hs (h _).mdifferentiable _ p

theorem restrict_full {U : ι → S.M → ℝ} (h : ∀ a, SmoothScalar A₄ (U a)) (a : Fin 4 × ι) :
    (S.restrict h₀ hs).full (fun a => U a ∘ S.inc h₀ hs) a = S.full U a ∘ S.inc h₀ hs :=
  funext fun p => restrict_d h₀ hs (h _).mdifferentiable _ p

theorem restrict_time {U : ι → S.M → ℝ} (h : ∀ a, SmoothScalar A₄ (U a)) (a : ι) :
    (S.restrict h₀ hs).time (fun a => U a ∘ S.inc h₀ hs) a = S.time U a ∘ S.inc h₀ hs :=
  funext fun p => restrict_d h₀ hs (h _).mdifferentiable _ p

variable (S)

theorem restrict_contract (G : Fin 3 × ι → S.M → ℝ) (a : Pair × ι) :
    (S.restrict h₀ hs).contract (fun a => G a ∘ S.inc h₀ hs) a = S.contract G a ∘ S.inc h₀ hs :=
  funext fun p => Finset.sum_congr rfl fun j _ =>
    congrArg (· * G (j,a.2) (S.inc h₀ hs p)) (congrFun (S.restrict_A h₀ hs (j,a.1)) p)

theorem restrict_contractR (G : Fin 3 × ι → S.M → ℝ) (a : (Fin 4 × Fin 4) × ι) :
    (S.restrict h₀ hs).contractR (fun a => G a ∘ S.inc h₀ hs) a = S.contractR G a ∘ S.inc h₀ hs :=
  funext fun p => Finset.sum_congr rfl fun j _ =>
    congrArg (· * G (j,a.2) (S.inc h₀ hs p)) (congrFun (S.restrict_R h₀ hs _) p)

theorem restrict_dA (μ : Fin 4) (a : Fin 3 × Pair) (p : (S.restrict h₀ hs).M) :
    (S.restrict h₀ hs).d μ ((S.restrict h₀ hs).A a) p = S.d μ (S.A a) (S.inc h₀ hs p) := by
  rw [S.restrict_A h₀ hs]
  exact restrict_d h₀ hs (S.A_smooth a).mdifferentiable μ p

theorem restrict_transportA (a : Pair × (Fin 3 × Pair)) :
    (S.restrict h₀ hs).transportA a = S.transportA a ∘ S.inc h₀ hs := by
  have h : (S.restrict h₀ hs).grad (S.restrict h₀ hs).A = fun a => S.grad S.A a ∘ S.inc h₀ hs :=
    funext fun a => funext fun p => S.restrict_dA h₀ hs a.1.succ a.2 p
  rw [transportA,h]
  exact S.restrict_contract h₀ hs (S.grad S.A) a

theorem restrict_nullA (a : (Fin 3 × Fin 3) × (Fin 3 × Pair) × (Fin 3 × Pair)) :
    (S.restrict h₀ hs).nullA a = S.nullA a ∘ S.inc h₀ hs := by
  funext p
  exact congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (S.restrict_dA h₀ hs _ _ p) (S.restrict_dA h₀ hs _ _ p))
    (congrArg₂ (· * ·) (S.restrict_dA h₀ hs _ _ p) (S.restrict_dA h₀ hs _ _ p))

theorem restrict_crossA (a : (Fin 3 × Fin 3) × Pair × Pair) :
    (S.restrict h₀ hs).crossA a = S.crossA a ∘ S.inc h₀ hs := by
  funext p
  change ∑ l : Fin 3, (S.restrict h₀ hs).d a.1.1.succ ((S.restrict h₀ hs).A (l,a.2.1)) p *
      (S.restrict h₀ hs).d l.succ ((S.restrict h₀ hs).A (a.1.2,a.2.2)) p =
    ∑ l : Fin 3, S.d a.1.1.succ (S.A (l,a.2.1)) (S.inc h₀ hs p) *
      S.d l.succ (S.A (a.1.2,a.2.2)) (S.inc h₀ hs p)
  simp only [restrict_dA]

theorem restrict_Q (α β γ δ : Fin 4) (p : (S.restrict h₀ hs).M) :
    Bel.entries ((S.restrict h₀ hs).frame p) ((S.restrict h₀ hs).Q p) α β γ δ =
      Bel.entries (S.frame (S.inc h₀ hs p)) (S.Q (S.inc h₀ hs p)) α β γ δ := by
  refine ((S.restrict h₀ hs).Q_entries α β γ δ p).trans
    (Eq.trans ?_ (S.Q_entries α β γ δ (S.inc h₀ hs p)).symm)
  simp only [restrict_R,restrict_dualR,Function.comp_apply]

theorem restrict_trilinear (p : (S.restrict h₀ hs).M) :
    (S.restrict h₀ hs).trilinear p = S.trilinear (S.inc h₀ hs p) := by
  unfold trilinear
  simp only [restrict_Q,restrict_conn]

end Restrict

end Curvature.Strategy.Slab
