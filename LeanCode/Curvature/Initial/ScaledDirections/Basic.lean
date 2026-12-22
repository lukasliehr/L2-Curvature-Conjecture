import Curvature.Initial.DiagonalFrame
import Curvature.Initial.DiagonalNormal

/-!
# Scaled directions of an ordered pair of phases

Lemma 62.14 (`st:fd084-1:scalar-rows`). The separation scale is
a real number constant in the spatial variable. Both divided
differences of the second fundamental forms use the same center.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double.Data
open Parabolic.Graph (Ambient)

variable {M : Metric} (D : Data M)

def R (d : ℝ) (x : Ambient) := d⁻¹ • (D.first.N x - D.second.N x)
def U₁ (d : ℝ) (x : Ambient) := d⁻¹ • D.X x
def U₂ (d : ℝ) (x : Ambient) := d⁻¹ • D.Y x
def S (d : ℝ) (x : Ambient) := D.σ x / d^2
def H (d : ℝ) (x : Ambient) := D.h x / d^2
def T (d : ℝ) (x : Ambient) : Chart.Form Ambient := d⁻¹ • D.δ x

theorem T_split (d : ℝ) (x : Ambient) (q : Phase M) :
    D.T d x = -(d⁻¹ • (D.first.theta x - q.theta x)) +
      d⁻¹ • (D.second.theta x - q.theta x) := by
  rw [T,δ,smul_sub,smul_sub,smul_sub]
  abel

theorem H_eq (d : ℝ) (x : Ambient) : D.H d x = D.S d x * (1 + D.s x) := by
  rw [H,S,h_factor,mul_div_right_comm]

variable {d : ℝ} (hd : 0 < d)
include hd

theorem dS (x : Ambient) : d * D.S d x = d⁻¹ * (1 - D.s x) := by
  rw [S,σ]
  field_simp

theorem dH (x : Ambient) : d * D.H d x = d⁻¹ * D.h x := by
  rw [H]
  field_simp

theorem R_eq (x : Ambient) : D.R d x = (d * D.S d x) • D.first.N x - D.U₁ d x := by
  rw [R,D.dS hd,U₁,X]
  module

theorem U₁_eq (x : Ambient) : D.U₁ d x = (d * D.S d x) • D.first.N x - D.R d x := by
  rw [D.R_eq hd,sub_sub_cancel]

theorem U₂_eq (x : Ambient) : D.U₂ d x = D.R d x + (d * D.S d x) • D.second.N x := by
  rw [R,D.dS hd,U₂,Y]
  module

theorem s_eq (x : Ambient) : D.s x = 1 - d^2 * D.S d x := by
  rw [S,mul_div_cancel₀ _ (pow_ne_zero _ hd.ne'),σ,sub_sub_cancel]

variable {x : Ambient} (hx : x ∈ D.U)
include hx

theorem H_pos : 0 < D.H d x := div_pos hx.2 (sq_pos_of_pos hd)

theorem inv_one_add_s : (1 + D.s x)⁻¹ = D.S d x * (D.H d x)⁻¹ := by
  have hp := (D.H_pos hd hx).ne'
  rw [D.H_eq] at hp ⊢
  rw [mul_inv,← mul_assoc,mul_inv_cancel₀ (left_ne_zero_of_mul hp),one_mul]

theorem S_pair : D.S d x = M.dot x (D.R d x) (D.R d x) / 2 := by
  rw [S,D.σ_eq hx.1,M.length_sq hx.1,R,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  field_simp

theorem S_eq : D.S d x = M.length x (D.R d x)^2 / 2 := by
  rw [M.length_sq hx.1,D.S_pair hd hx]

omit hd hx in
theorem U₁_first (d : ℝ) (hx : x ∈ D.U) : M.dot x (D.U₁ d x) (D.first.N x) = 0 := by
  rw [U₁,map_smul,smul_apply,D.X_first hx.1,smul_zero]

theorem U₁_second : M.dot x (D.U₁ d x) (D.second.N x) = d * D.H d x := by
  rw [U₁,map_smul,smul_apply,D.X_second hx.1,smul_eq_mul,D.dH hd]

theorem U₂_first : M.dot x (D.U₂ d x) (D.first.N x) = d * D.H d x := by
  rw [U₂,map_smul,smul_apply,D.Y_first hx.1,smul_eq_mul,D.dH hd]

omit hd hx in
theorem U₂_second (d : ℝ) (hx : x ∈ D.U) : M.dot x (D.U₂ d x) (D.second.N x) = 0 := by
  rw [U₂,map_smul,smul_apply,D.Y_second hx.1,smul_zero]

end Curvature.Initial.Double.Data
