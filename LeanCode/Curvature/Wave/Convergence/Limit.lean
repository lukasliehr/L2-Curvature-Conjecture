import Curvature.Wave.Convergence.Sequence
import Curvature.Wave.Regularized

/-!
# Uniform convergence at every order, including order zero

For `st:a3-linear-wave:euclidean`, the energy two orders higher makes
the residual small. The equation for differences then gives the
Cauchy property at each positive order. The order-zero statement uses
the contractive inclusion from order one. Operator bounds and the
equation give uniform convergence of the derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Wave.Convergence.Sequence

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ} {h : S.Bounded T lam Λ}
    {u₀ : ∀ m : ℕ, H d q m} {f : ∀ m : ℕ, ℝ → H d q m}

theorem nonempty (h : S.Bounded T lam Λ) (h₀ : Compatible u₀)
    (hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Icc 0 T))
    (hfc : ∀ t ∈ Icc 0 T, Compatible (fun m => f m t)) :
    Nonempty (Sequence h u₀ f) := by
  choose u v hi hs hc hu hv he using fun N => h.regularized N h₀ hf hfc
  exact ⟨⟨u,v,fun m => (hf m).continuousOn,hi,hs,hc,hu,hv,fun N m t ht => (he N m t ht).1,
    fun N m t ht => (he N m t ht).2⟩⟩

variable (A : Sequence h u₀ f) (hb : Energy h)
include hb

theorem error_rate (m : ℕ) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc 0 T, ‖A.error N m t‖ ≤ (N:ℝ)⁻¹ * K := by
  obtain ⟨C,hC,h₁⟩ := h.principal_bound m
  obtain ⟨C',hC',h₂⟩ := h.principal_bound (m+1)
  refine ⟨(C' + C) * majorant h u₀ f (m+2),fun N hN t ht => ?_⟩
  have H := h.residual_bound hN (h₁ t ht) (h₂ t ht) (h.lower_principal (Nat.le_succ m) ht)
    (A.lower_u N (m+1) ht)
  rw [← mul_assoc]
  exact H.trans (mul_le_mul_of_nonneg_left (A.bound hb N (by omega : 1 ≤ m+2) ht)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (add_nonneg hC' hC)))

theorem error_tendsto (m : ℕ) : TendstoUniformlyOn (fun N => A.error N m) 0 atTop (Icc 0 T) := by
  obtain ⟨_,hk⟩ := A.error_rate hb m
  exact uniform_zero hk

theorem difference_rate {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ M : ℕ, 1 ≤ M → ∀ t ∈ Icc 0 T,
      ‖A.u N m t - A.u M m t‖ ≤ (N:ℝ)⁻¹ * K + (M:ℝ)⁻¹ * K := by
  obtain ⟨C,hC⟩ := A.error_rate hb m
  refine ⟨SupportBound.energyConstant d m T lam Λ (S.M T m) * T * C,
    fun N hN M hM t ht => ?_⟩
  exact (A.difference hb N M hm (hC N hN) (hC M hM) ht).trans_eq (by ring)

theorem cauchy (m : ℕ) : UniformCauchySeqOn (fun N => A.u N m) atTop (Icc 0 T) := by
  by_cases hm : 1 ≤ m
  · obtain ⟨_,hk⟩ := A.difference_rate hb hm
    exact uniform_cauchy hk
  obtain ⟨K,hK⟩ := A.difference_rate hb (Nat.succ_pos m)
  apply uniform_cauchy (K := K)
  intro N hN M hM t ht
  change ‖A.u N m t - A.u M m t‖ ≤ _
  rw [← A.lower_u N m ht,← A.lower_u M m ht,← map_sub]
  exact (lower_bound _ _).trans (hK N hN M hM t ht)

/-- Order-by-order limits of the same regularization sequence. -/
def field (hb : Energy h) (m : ℕ) : ℝ → H d q m :=
  (limit (A.cauchy hb m)).choose

theorem field_tendsto (m : ℕ) :
    TendstoUniformlyOn (fun N => A.u N m) (A.field hb m) atTop (Icc 0 T) :=
  (limit (A.cauchy hb m)).choose_spec

theorem field_initial (m : ℕ) : A.field hb m 0 = u₀ m :=
  tendsto_nhds_unique ((A.field_tendsto hb m).tendsto_at (left_mem_Icc.mpr h.time.le))
    (tendsto_const_nhds.congr (fun N => (A.initial N m).symm))

theorem field_compatible {t : ℝ} (ht : t ∈ Icc 0 T) :
    Compatible (fun m => A.field hb m t) :=
  fun m => common_limit (lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)))
    (A.field_tendsto hb (m+1)) (A.field_tendsto hb m) (fun N _ hu => A.lower_u N m hu) ht

/-- Only the estimate at the original order is used here. -/
theorem field_bound {s : ℕ} (hs : 1 ≤ s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖A.field hb s t‖ ≤ majorant h u₀ f s :=
  le_of_tendsto ((A.field_tendsto hb s).tendsto_at ht).norm
    (.of_forall fun N => A.bound hb N hs ht)

def velocity (hb : Energy h) (m : ℕ) (t : ℝ) : H d q m :=
  h.inverse m t (f m t - h.principal m t (A.field hb (m+1) t))

theorem velocity_tendsto (m : ℕ) :
    TendstoUniformlyOn (fun N => A.v N m) (A.velocity hb m) atTop (Icc 0 T) := by
  obtain ⟨C,hC,h₁⟩ := h.principal_bound m
  obtain ⟨D,hD,h₂⟩ := h.inverse_bound m
  have hL := uniform_apply hC h₁ (A.field_tendsto hb (m+1))
  have hF := (uniform_const (Icc 0 T) (f m)).add (A.error_tendsto hb m)
  rw [add_zero] at hF
  exact (uniform_apply hD h₂ (hF.sub hL)).congr
    (.of_forall fun N _ ht => (A.velocity_eq N m ht).symm)

theorem velocity_compatible {t : ℝ} (ht : t ∈ Icc 0 T) :
    Compatible (fun m => A.velocity hb m t) :=
  fun m => common_limit (lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)))
    (A.velocity_tendsto hb (m+1)) (A.velocity_tendsto hb m)
    (fun N r hu => A.compatible_v N r hu m) ht

theorem field_derivative (m : ℕ) :
    ContDiffOn ℝ 1 (A.field hb m) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (A.field hb m) (A.velocity hb m t) (Icc 0 T) t := by
  apply derivative_limit h.time (fun N => (A.smooth N m).of_le (by simp)) (A.field_tendsto hb m)
  exact (A.velocity_tendsto hb m).congr (.of_forall fun N t ht =>
    ((A.deriv N m t ht).derivWithin (uniqueDiffOn_Icc h.time _ ht)).symm)

theorem field_solves (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    h.solves none m t (A.field hb (m+1) t) (A.velocity hb m t) (f m t) := by
  rw [h.unprojected,velocity,h.cancel_inverse m ht,sub_add_cancel]

end Curvature.Wave.Convergence.Sequence
