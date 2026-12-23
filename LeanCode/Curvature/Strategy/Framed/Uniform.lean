import Curvature.Strategy.Framed.Product

/-!
# Uniform normal products

Definition `st:fd149-2:product`. A maximal vacuum product `-n²dt² + g(t)` on `[0,S] × ℝ³` with an
adapted frame, whose lapse and slice metrics have uniform bounds in the product coordinates. No
Coulomb condition and no smallness is imposed.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Angular (Space)
open Bel (ChartPoint ChartSpace)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

/-- **Definition** `st:fd149-2:product`. The metric, the positive lapse and the adapted frame are
fields of `Framed`, smooth by local extension at both caps. -/
structure UniformProduct (S Λ : ℝ) extends Framed S where
  time : S ≤ 1
  one : 1 ≤ Λ
  lapse : ∀ z ∈ slab S, n z ∈ Icc (1/2:ℝ) 1
  comparison : ∀ z ∈ slab S, ∀ v, Λ⁻¹ * ‖v‖^2 ≤ g z v v ∧ g z v v ≤ Λ * ‖v‖^2
  limit : ∀ t ∈ Icc 0 S, Tendsto (fun x => n (t,x)) (cocompact ChartSpace) (𝓝 1)
  vacuum : toFramed.Vacuum
  maximal : toFramed.Maximal

/-- The fields of a uniform normal product in provisional lapse data. -/
def Data.uniform {s Λ η : ℝ} (D : Data s Λ η) : UniformProduct s Λ where
  toFramed := D.toFramed
  time := D.time.2
  one := D.one
  lapse := D.lapse
  comparison := D.comparison
  limit := D.limit
  vacuum := D.vacuum
  maximal := D.maximal

namespace UniformProduct

variable {S Λ : ℝ} (D : UniformProduct S Λ)

/-- The connection setting on the manifold `[0,S] × ℝ³`. -/
def setting : Connection.Setting A D.field (cutClock D.times) := Framed.setting D.maximal

theorem setting_vacuum : D.setting.metric.Vacuum := Framed.setting_vacuum (hm := D.maximal) D.vacuum

/-- The slices `{τ} × ℝ³` with the inclusions `x ↦ (τ,x)` form a temporal slab. -/
theorem temporal : Coarea.TemporalSlab (V := Space) A D.field D.times (cutClock D.times)
    (fun _ => Space) slice := D.slabMetric.temporal

/-- The field T is the future unit normal of the time function. -/
theorem normal_eq (q : D.times × Space) :
    dι q (normal A D.field (cutClock D.times) q) = D.T (incl q) := D.slabMetric.normal_eq q

/-- The gradient of the time function is `-n⁻²∂_t = -n⁻¹T`. -/
theorem clock_gradient (q : D.times × Space) :
    dι q (gradient A D.field (cutClock D.times) q) = -(D.n (incl q))⁻¹ • D.T (incl q) :=
  D.slabMetric.clock_gradient q

theorem lapse_eq (q : D.times × Space) :
    Curvature.lapse A D.field (cutClock D.times) q = D.n (incl q) := D.slabMetric.lapse_eq q

/-- The metric of a slice is the coefficient `g(τ)`. -/
theorem slice_metric (r : D.times) (x v w : Space) :
    inducedField 𝓘(ℝ,Space) A (slice r) D.field x v w = D.g ((r:ℝ),x) v w :=
  D.toFramed.slice_metric r x v w

/-- The second form of a slice is `k(X,Y) = -𝐠(D_X T,Y)`. -/
theorem second_eq (z : ChartPoint) (u v : ChartSpace) :
    D.k z u v = -D.metric z (D.derivative D.T z (0,u)) (0,v) := D.k_pair z u v

/-- The array `A = (A_i)` has the entries `(A_i)^α_β` of `D_{e_i} e_β = Σ_α (A_i)^α_β e_α`. -/
theorem connection_eq (i : Fin 3) (β : Fin 4) (z : ChartPoint) :
    D.derivative (D.e β) z (D.e i.succ z) = ∑ α, D.spatial (i,α,β) z • D.e α z :=
  D.derivative_frame z _ β

/-- The leaf derivative `∇_{e_i} e_j`. -/
def leafDerivative (i j : Fin 3) (z : ChartPoint) : ChartSpace :=
  (fderivWithin ℝ (D.e j.succ) (slab S) z (D.e i.succ z)).2 +
    Chart.christoffel (D.leafMetric z.1) z.2 (D.e i.succ z).2 (D.e j.succ z).2

/-- The array `Γ = (g(∇_{e_i} e_j,e_l))`. -/
def gamma (a : Fin 3 × Fin 3 × Fin 3) (z : ChartPoint) : ℝ :=
  D.g z (D.leafDerivative a.1 a.2.1 z) (D.e a.2.2.succ z).2

/-- The array Γ consists of entries of A. -/
theorem gamma_eq (a : Fin 3 × Fin 3 × Fin 3) {z : ChartPoint} (hz : z ∈ slab S) :
    D.gamma a z = D.spatial (a.1,a.2.2.succ,a.2.1.succ) z := by
  have hp (m l : Fin 3) : D.g z (D.e m.succ z).2 (D.e l.succ z).2 = if m = l then 1 else 0 := by
    have h := D.ortho z hz m.succ l.succ
    change D.metric z (D.e m.succ z) (D.e l.succ z) = _ at h
    rw [Fields.metric_apply,D.spatial_time hz m] at h
    simp only [mul_zero,zero_mul,zero_add] at h
    rw [h]
    by_cases hml : m = l
    · simp [hml]
    · simp [hml]
  rw [gamma,leafDerivative,D.leaf_frame hz]
  simp only [map_sum,map_smul,sum_apply,smul_apply,hp,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

end UniformProduct
end Curvature.Optical.Lapse
