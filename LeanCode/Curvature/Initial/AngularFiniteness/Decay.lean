import Curvature.Initial.AngularFiniteness.Basic

/-!
# Quadratic decay under contraction in moving frames

Uniformly bounded vectors may enter any slot. Only the decay at
the Cartesian axes is needed, by linearity in each argument.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.AngularFiniteness
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box dV)
open ForcedStrip (Phase Direction S2 AmbientTensor)
open ForcedStrip.Norms (leafH mixedH horizontal mixedComponents componentsH
  timeLp timeSup timeMeasure stripLp stripSup)
open Sobolev (axis)
open RicciCoordinates (Mat form)
open AngularDecay (Rapid)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε : ℝ} {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def Decay (F : Phase) (w : Sphere) (A : Ambient → V) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ box 2, ‖A (F.X w z)‖ ≤ K * power (-2) z.2

theorem decay {A : Ambient → V} (h : Rapid F w A) : Decay F w A :=
  h.bound [] 2 (by norm_num)

namespace Decay
variable {A : Ambient → V} {B : Ambient → E}

omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
theorem dominated (h : Decay F w A) {L : ℝ} (hl : 0 ≤ L)
    (he : ∀ x ∈ F.S w, ‖B x‖ ≤ L * ‖A x‖) : Decay F w B := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨L*K,mul_nonneg hl hK,fun z hz => ?_⟩
  rw [mul_assoc]
  exact (he _ (F.mem w hz)).trans (mul_le_mul_of_nonneg_left (hh z hz) hl)

omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
theorem sums {ι : Type*} [Fintype ι] {U : ι → Ambient → V}
    (h : ∀ i, Decay F w (U i)) {L : ℝ} (hl : 0 ≤ L)
    (he : ∀ x ∈ F.S w, ‖B x‖ ≤ ∑ i, L * ‖U i x‖) : Decay F w B := by
  unfold Decay at h
  choose K hn hb using h
  refine ⟨∑ i, L * K i,Finset.sum_nonneg fun i _ => mul_nonneg hl (hn i),fun z hz => ?_⟩
  rw [Finset.sum_mul]
  exact (he _ (F.mem w hz)).trans (Finset.sum_le_sum fun i _ => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb i z hz) hl)

theorem sqrt_sum {ι : Type*} [Fintype ι] {U : ι → Ambient → ℝ}
    (h : ∀ i, Decay F w (U i)) :
    Decay F w (fun x => √(∑ i, U i x ^ 2)) := by
  refine sums h zero_le_one fun x _ => ?_
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i => |U i x|) (fun _ _ => abs_nonneg _)⟩

theorem apply (M : Ambient → Ambient → V) (Y : Ambient → Ambient)
    (h : ∀ i : Fin 3, Decay F w (fun x => M x (axis i)))
    (hm : ∀ x ∈ F.S w, ∃ T : Ambient →ₗ[ℝ] V, ∀ u, T u = M x u)
    (hy : ∀ x ∈ F.S w, ‖Y x‖ ≤ 2) : Decay F w (fun x => M x (Y x)) := by
  refine sums (U := fun i x => M x (axis i)) h (by norm_num : (0:ℝ) ≤ 2) ?_
  intro x hx
  obtain ⟨T,ht⟩ := hm x hx
  have he : T (Y x) = ∑ i, Y x i • T (axis i) := by
    rw [← Finset.sum_congr rfl (fun i _ => map_smul T (Y x i) (axis i)),
      ← map_sum,Sobolev.sum_coord_axis]
  simp only [← ht]
  rw [he]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (Y x) i).trans (hy x hx)) (norm_nonneg _)

theorem pair (M : Ambient → Ambient → Ambient → V) (Y Z : Ambient → Ambient)
    (h : ∀ i j : Fin 3, Decay F w (fun x => M x (axis i) (axis j)))
    (hm : ∀ x ∈ F.S w, ∃ T : Ambient →L[ℝ] Ambient →L[ℝ] V, ∀ u v, T u v = M x u v)
    (hy : ∀ x ∈ F.S w, ‖Y x‖ ≤ 2) (hz : ∀ x ∈ F.S w, ‖Z x‖ ≤ 2) :
    Decay F w (fun x => M x (Y x) (Z x)) := by
  refine apply (fun x v => M x (Y x) v) Z (fun j => ?_) ?_ hz
  · refine apply (fun x u => M x u (axis j)) Y (fun i => h i j) ?_ hy
    intro x hx
    obtain ⟨T,ht⟩ := hm x hx
    exact ⟨(T.flip (axis j)).toLinearMap,fun u => ht u _⟩
  intro x hx
  obtain ⟨T,ht⟩ := hm x hx
  exact ⟨(T (Y x)).toLinearMap,ht _⟩

omit [NormedSpace ℝ V] in
theorem bounded (h : Decay F w A) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ F.S w, ‖A x‖ ≤ K := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨K,hK,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (hh _ hz).trans (mul_le_of_le_one_right hK
    (Real.rpow_le_one_of_one_le_of_nonpos (Parabolic.Continuation.Weight.one_le _) (by norm_num)))

theorem sup {f : Ambient → ℝ} (h : Decay F w f) : stripSup F w f < ⊤ := by
  obtain ⟨K,hK,hh⟩ := h.bounded
  refine lt_of_le_of_lt (iSup_le fun x => iSup_le fun hx => ?_) (ENNReal.ofReal_lt_top (r := K))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hh x hx)

end Decay
end Curvature.Initial.AngularFiniteness
