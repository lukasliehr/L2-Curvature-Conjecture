import Curvature.Initial.Double

/-!
# The two projected normals

Lemma `st:initial-dd:frame`. All identities hold on the entire
open metric domain, including the parallel and antiparallel loci.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)

theorem Metric.length_sq (M : Metric) {x : Ambient} (hx : x ∈ M.Ω) (v : Ambient) :
    M.length x v ^ 2 = M.dot x v v := by
  apply Real.sq_sqrt
  by_cases hv : v = 0
  · simp [hv]
  exact (M.pos hx hv).le

namespace Data
variable {M : Metric} (D : Data M) {x : Ambient}

theorem h_factor (x : Ambient) : D.h x = D.σ x * (1 + D.s x) := by
  unfold h σ
  ring

variable (hx : x ∈ M.Ω)
include hx

theorem X_first : M.dot x (D.X x) (D.first.N x) = 0 := by
  rw [X,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,D.first.unit hx,
    M.symmetric hx (D.second.N x) _,mul_one]
  exact sub_self _

theorem X_second : M.dot x (D.X x) (D.second.N x) = D.h x := by
  rw [X,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,D.second.unit hx,h,sq]
  rfl

theorem Y_second : M.dot x (D.Y x) (D.second.N x) = 0 := by
  rw [← (D.exchange_fields hx).1]
  exact D.exchange.X_first hx

theorem Y_first : M.dot x (D.Y x) (D.first.N x) = D.h x := by
  rw [← (D.exchange_fields hx).1,← (D.exchange_fields hx).2.2.1]
  exact D.exchange.X_second hx

theorem X_sq : M.length x (D.X x) ^ 2 = D.h x := by
  rw [M.length_sq hx]
  conv_lhs => arg 2; rw [X]
  rw [map_sub,map_smul,smul_eq_mul,D.X_first hx,D.X_second hx,mul_zero,sub_zero]

theorem Y_sq : M.length x (D.Y x) ^ 2 = D.h x := by
  rw [← (D.exchange_fields hx).1,D.exchange.X_sq hx,(D.exchange_fields hx).2.2.1]

theorem σ_eq : D.σ x = M.length x (D.first.N x - D.second.N x) ^ 2 / 2 := by
  rw [M.length_sq hx,map_sub,map_sub,sub_apply,sub_apply,D.first.unit hx,
    D.second.unit hx,M.symmetric hx (D.second.N x) _,σ,s]
  ring

theorem X_u : fderiv ℝ D.first.u x (D.X x) = 0 := by
  rw [D.first.du hx,M.symmetric hx,D.X_first hx,mul_zero]

theorem X_u' : fderiv ℝ D.second.u x (D.X x) = D.h x / D.second.a x := by
  rw [D.second.du hx,M.symmetric hx,D.X_second hx,div_eq_inv_mul]

theorem Y_u' : fderiv ℝ D.second.u x (D.Y x) = 0 := by
  rw [D.second.du hx,M.symmetric hx,D.Y_second hx,mul_zero]

theorem Y_u : fderiv ℝ D.first.u x (D.Y x) = D.h x / D.first.a x := by
  rw [D.first.du hx,M.symmetric hx,D.Y_first hx,div_eq_inv_mul]

end Data
end Curvature.Initial.Double
