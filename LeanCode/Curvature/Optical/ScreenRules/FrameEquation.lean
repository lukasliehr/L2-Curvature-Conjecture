import Curvature.ProductSlab.SliceHessian

/-!
# Cartesian equation for an orthonormal frame

Lemma `st:fm115-1:frame-equation`. An orthonormal frame at a point expands
every vector by its metric components, and the entries of the inverse column
matrix are the metric components of the coordinate vectors. Expanding the
direction and the value of the covariant derivative gives the equation in
the Cartesian chart, first for the Christoffel symbols of a chart metric and
then for the Levi-Civita connection of a Riemannian metric on `ℝ³`.
-/

open Module Set Manifold
open scoped ContDiff Matrix Manifold
noncomputable section

namespace Curvature.Optical.ScreenRules

open Angular (Space)
open Chart (Form christoffel)
open Restart.Completed (sum_axis)
open Sobolev (Domain axis)

section Chart

variable {d : ℕ} {g : Domain d → Form (Domain d)} {E : Fin d → Domain d → Domain d} {x : Domain d}

/-- The Cartesian column matrix of a frame. -/
def columns (E : Fin d → Domain d → Domain d) (x : Domain d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a i => E i x a

/-- The matrix `(Γᵃ_{jb})_{a,b}` of the Christoffel symbols. -/
def symbols (g : Domain d → Form (Domain d)) (j : Fin d) (x : Domain d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => christoffel g x (axis j) (axis b) a

/-- The covariant derivative of a vector field in the Cartesian chart. -/
def chartNabla (g : Domain d → Form (Domain d)) (Y : Domain d → Domain d) (x u : Domain d) :
    Domain d := fderiv ℝ Y x u + christoffel g x u (Y x)

/-- The array `(g(∇_{E_m} E_i, E_l))_{l,i}` in the Cartesian chart. -/
def chartArray (g : Domain d → Form (Domain d)) (E : Fin d → Domain d → Domain d) (m : Fin d)
    (x : Domain d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun l i => g x (chartNabla g (E i) x (E m x)) (E l x)

theorem chartNabla_sum (Y : Domain d → Domain d) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (u : ι → Domain d) :
    chartNabla g Y x (∑ m ∈ s, c m • u m) = ∑ m ∈ s, c m • chartNabla g Y x (u m) := by
  simp only [chartNabla,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_add,
    Finset.sum_add_distrib]

/-- Expansion in a frame which is orthonormal at the point. -/
theorem frame_expand (ho : ∀ i l, g x (E i x) (E l x) = if i = l then 1 else 0) (v : Domain d) :
    ∑ m, g x v (E m x) • E m x = v := by
  have hl : LinearIndependent ℝ fun i => E i x := by
    refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
    have h := congrArg (fun w => g x w (E l x)) hc
    simpa [map_sum,ho] using h
  let b := basisOfLinearIndependentOfCardEqFinrank' (fun i => E i x) hl (by simp)
  have hb (i : Fin d) : b i = E i x := by simp [b]
  have he := b.sum_repr v
  simp only [hb] at he
  have hc (l : Fin d) : g x v (E l x) = b.repr v l := by
    conv_lhs => rw [← he]
    simp [map_sum,ho]
  simp only [hc]
  exact he

theorem columns_inv (ho : ∀ i l, g x (E i x) (E l x) = if i = l then 1 else 0) :
    (columns E x)⁻¹ = Matrix.of fun m j => g x (axis j) (E m x) := by
  refine Matrix.inv_eq_left_inv ?_
  ext m i
  have h : ∑ a, E i x a * g x (axis a) (E m x) = g x (E i x) (E m x) := by
    conv_rhs => rw [← sum_axis (E i x)]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [columns,Matrix.of_apply,mul_comm (g x _ _)]
  rw [h,ho]
  exact if_congr eq_comm rfl rfl

/-- The equation for a single field of the frame. -/
theorem frame_vector (ho : ∀ i l, g x (E i x) (E l x) = if i = l then 1 else 0)
    (u : Domain d) (i : Fin d) :
    fderiv ℝ (E i) x u = -christoffel g x u (E i x) +
      ∑ m, ∑ l, (g x u (E m x) * chartArray g E m x l i) • E l x := by
  have h : chartNabla g (E i) x u =
      ∑ m, ∑ l, (g x u (E m x) * chartArray g E m x l i) • E l x := by
    conv_lhs => rw [← frame_expand ho u,chartNabla_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_lhs => rw [← frame_expand ho (chartNabla g (E i) x (E m x)),Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => smul_smul _ _ _
  rw [← h,chartNabla]
  abel

/-- The matrix equation in a chart, for a metric form and a frame at one point. -/
theorem chart_equation (hE : ∀ i, DifferentiableAt ℝ (E i) x)
    (ho : ∀ i l, g x (E i x) (E l x) = if i = l then 1 else 0) (j : Fin d) :
    (Matrix.of fun a i => fderiv ℝ (fun y => columns E y a i) x (axis j)) =
      -(symbols g j x) * columns E x +
        columns E x * ∑ m, (columns E x)⁻¹ m j • chartArray g E m x := by
  ext a i
  have h₁ : fderiv ℝ (fun y => columns E y a i) x (axis j) = fderiv ℝ (E i) x (axis j) a :=
    DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x
      (hE i).hasFDerivAt).fderiv _
  have h₂ : ∑ b, christoffel g x (axis j) (axis b) a * E i x b =
      christoffel g x (axis j) (E i x) a := by
    conv_rhs => rw [← sum_axis (E i x)]
    simp only [map_sum,map_smul,WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,mul_comm]
  rw [Matrix.of_apply,h₁,frame_vector ho,Matrix.add_apply,Matrix.neg_mul,Matrix.neg_apply,
    Matrix.mul_apply,Matrix.mul_apply,columns_inv ho]
  simp only [symbols,columns,Matrix.of_apply,h₂,Matrix.sum_apply,Matrix.smul_apply,
    WithLp.ofLp_add,WithLp.ofLp_neg,WithLp.ofLp_sum,WithLp.ofLp_smul,Pi.add_apply,Pi.neg_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

end Chart

section Riemannian

local notation "S₃" => 𝓘(ℝ,Space)

variable {h : BilinearField 𝓘(ℝ,Space) Space} (hh : IsRiemannian 𝓘(ℝ,Space) h)
    {E : Fin 3 → Space → Space}

/-- The array `A_m = (g(∇_{E_m} E_i, E_l))_{l,i}` of the Levi-Civita connection. -/
def frameArray (E : Fin 3 → Space → Space) (m : Fin 3) (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun l i => h x (hh.toSmoothMetric.vectorDerivative (E i) x (E m x)) (E l x)

theorem frameArray_chart (hE : ∀ i, ContDiff ℝ ∞ (E i)) (m : Fin 3) (x : Space) :
    frameArray hh E m x = chartArray (CoordinateDensity.form (d := 3) h) E m x := by
  ext l i
  exact congrArg (fun v : Space => h x v (E l x)) (ProductSlab.flat_derivative hh (hE i) x (E m x))

/-- For a smooth metric on `ℝ³` with Christoffel matrices `Γ_j` and a smooth orthonormal frame
with Cartesian column matrix `E`, one has `∂_j E = -Γ_j E + E B_j` with
`B_j = ∑_m (E⁻¹)^m_j A_m`. -/
theorem frame_equation (hE : ∀ i, ContDiff ℝ ∞ (E i))
    (ho : ∀ x i l, h x (E i x) (E l x) = if i = l then 1 else 0) (j : Fin 3) (x : Space) :
    (Matrix.of fun a i => fderiv ℝ (fun y => columns E y a i) x (axis j)) =
      -(symbols (CoordinateDensity.form (d := 3) h) j x) * columns E x +
        columns E x * ∑ m, (columns E x)⁻¹ m j • frameArray hh E m x := by
  simp only [frameArray_chart hh hE]
  exact chart_equation (g := CoordinateDensity.form (d := 3) h)
    (fun i => (hE i).differentiable (by simp) x) (ho x) j

end Riemannian

end Curvature.Optical.ScreenRules
