import Curvature.Initial.ScaledDirections.Vectors

/-!
# Divergence of the two scaled tangent fields

Lemma 62.14 (`st:fd084-1:scalar-rows`). Contract the normal
derivatives before reducing the remaining normal derivative of
the angle. The second formula follows by exchanging the phases
on the common open metric domain.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double.Data
open Parabolic.Graph (Ambient)

variable {M : Metric} (D : Data M) {d : ℝ} {x : Ambient}

theorem trace_T (d : ℝ) (x : Ambient) :
    M.trace x (D.T d x) =
      d⁻¹ * (M.trace x (D.second.theta x) - M.trace x (D.first.theta x)) := by
  have he : M.raise x (D.T d x) =
      d⁻¹ • (M.raise x (D.second.theta x) - M.raise x (D.first.theta x)) :=
    ContinuousLinearMap.ext (D.raise_T d x)
  rw [Metric.trace,he,map_smul,map_sub,smul_eq_mul]
  rfl

theorem exchange_U₁ (d : ℝ) (hx : x ∈ D.U) :
    D.exchange.U₁ d x = D.U₂ d x := by rw [U₁,U₂,(D.exchange_fields hx.1).1]

theorem exchange_U₂ (d : ℝ) (hx : x ∈ D.U) :
    D.exchange.U₂ d x = D.U₁ d x := by rw [U₂,U₁,(D.exchange_fields hx.1).2.1]

theorem exchange_T (d : ℝ) (x : Ambient) : D.exchange.T d x = -(D.T d x) := by
  simp only [T,δ,exchange,← smul_neg,neg_sub]

theorem exchange_ds (hx : x ∈ D.U) : fderiv ℝ D.exchange.s x = fderiv ℝ D.s x :=
  (show D.exchange.s =ᶠ[𝓝 x] D.s from
    (M.open_set.eventually_mem hx.1).mono fun _ hy => D.exchange_s hy).fderiv_eq

theorem exchange_div (d : ℝ) (hx : x ∈ D.U) : M.div (D.exchange.U₁ d) x = M.div (D.U₂ d) x := by
  have he : D.exchange.U₁ d =ᶠ[𝓝 x] D.U₂ d :=
    (D.open_U.eventually_mem hx).mono fun _ hy => D.exchange_U₁ d hy
  rw [M.div_trace,M.div_trace,Metric.nabla,Metric.nabla,he.fderiv_eq (𝕜 := ℝ),he.eq_of_nhds]

variable (hd : 0 < d) (hx : x ∈ D.U)
include hd hx

theorem Ns :
    fderiv ℝ D.s x (D.first.N x) / d =
      M.dot x (D.first.alpha x) (D.U₁ d x) +
      D.s x * M.dot x (D.second.alpha x) (D.U₂ d x) +
      d * D.second.theta x (D.U₂ d x) (D.U₂ d x) := by
  have he : fderiv ℝ D.s x (D.first.N x) =
      M.dot x (D.first.alpha x) (D.second.N x) +
      M.dot x (D.first.N x) (M.nabla D.second.N x (D.first.N x)) :=
    M.vector_compatible hx.1 (D.first.normal_diff hx.1) (D.second.normal_diff hx.1) _
  rw [he,M.symmetric hx.1 (D.first.N x) (M.nabla D.second.N x (D.first.N x)),
    D.second.nabla_normal hx.1,map_add,add_apply,M.musical hx.1]
  simp only [U₁,U₂,X,Y,map_smul,map_sub,smul_apply,sub_apply,smul_eq_mul,
    D.first.alpha_tangent hx.1,D.second.alpha_tangent hx.1,
    (D.second.theta_normal hx.1 _).1,(D.second.theta_normal hx.1 _).2,
    mul_zero,sub_zero,s]
  field_simp
  ring

theorem Ns' :
    fderiv ℝ D.s x (D.second.N x) / d =
      M.dot x (D.second.alpha x) (D.U₂ d x) +
      D.s x * M.dot x (D.first.alpha x) (D.U₁ d x) +
      d * D.first.theta x (D.U₁ d x) (D.U₁ d x) := by
  have h := D.exchange.Ns hd (show x ∈ D.exchange.U by rwa [exchange_U])
  rw [D.exchange_ds hx,D.exchange_s hx.1,D.exchange_U₁ d hx,D.exchange_U₂ d hx] at h
  exact h

theorem div_U₁ :
    M.div (D.U₁ d) x = M.trace x (D.T d x) +
      d * D.S d x * M.trace x (D.first.theta x) - fderiv ℝ D.s x (D.first.N x) / d := by
  have hn := D.first.normal_diff hx.1
  have hm := D.second.normal_diff hx.1
  have hp : DifferentiableAt ℝ (fun y => D.s y • D.first.N y) x := (D.s_diff hx).smul hn
  have hv : DifferentiableAt ℝ D.X x := hm.sub hp
  change M.div (fun y => d⁻¹ • D.X y) x = _
  rw [M.divergence_product (differentiableAt_const d⁻¹) hv,fderiv_const_apply,zero_apply,zero_add]
  have he : D.X = D.second.N - (fun y => D.s y • D.first.N y) := rfl
  rw [he,M.divergence_sub hm hp,M.divergence_product (D.s_diff hx) hn,
    D.first.div_normal hx.1,D.second.div_normal hx.1,D.trace_T,D.dS hd]
  ring

theorem div_U₂ :
    M.div (D.U₂ d) x = -(M.trace x (D.T d x)) +
      d * D.S d x * M.trace x (D.second.theta x) - fderiv ℝ D.s x (D.second.N x) / d := by
  have h := D.exchange.div_U₁ hd (show x ∈ D.exchange.U by rwa [exchange_U])
  rw [D.exchange_div d hx,D.exchange_ds hx,S,(D.exchange_fields hx.1).2.2.2.1,
    D.exchange.trace_T] at h
  rw [D.trace_T,← mul_neg,neg_sub]
  exact h

end Curvature.Initial.Double.Data
