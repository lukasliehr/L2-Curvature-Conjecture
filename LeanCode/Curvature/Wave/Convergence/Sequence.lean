import Curvature.Wave.Convergence.Residual
import Curvature.Wave.Convergence.Uniform
import Curvature.Wave.SupportBound.Constants
import Curvature.Wave.Regularized.Coefficients

/-!
# Energy estimates for the family of regularized solutions

The energy at order s is kept with its original data and constant.
For differences the unprojected equation has zero initial value,
so only the norm of the difference of the two residuals remains.

See `st:a3-linear-wave:euclidean`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Wave.Convergence

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ} {h : S.Bounded T lam Λ}
    {u₀ : ∀ m : ℕ, H d q m} {f : ∀ m : ℕ, ℝ → H d q m}

/-- The support-independent estimate applied at any cutoff, including
the identity. The final theorem supplies this from the coefficient data. -/
def Energy (h : S.Bounded T lam Λ) : Prop :=
  ∀ (P : Cutoff) (m : ℕ), 1 ≤ m → ∀ {U : ℝ → H d q ↑(m+1 : ℕ)} {V F : ℝ → H d q m},
    ContinuousOn U (Icc 0 T) → ContinuousOn V (Icc 0 T) → ContinuousOn F (Icc 0 T) →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt
      (fun r => lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) (U r)) (V t) (Icc 0 T) t) →
    (∀ t ∈ Icc 0 T, h.solves P m t (U t) (V t) (F t)) →
    ∀ t ∈ Icc 0 T, ‖lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) (U t)‖ ≤
      SupportBound.energyConstant d m T lam Λ (S.M T m) *
        (‖lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) (U 0)‖ + ∫ r in (0:ℝ)..T, ‖F r‖)

/-- Real representatives of the same regularized solution and derivative
in the entire Sobolev tower. The varying index is the projection radius. -/
structure Sequence (h : S.Bounded T lam Λ) (u₀ : ∀ m : ℕ, H d q m)
    (f : ∀ m : ℕ, ℝ → H d q m) where
  u : ℕ → ∀ m : ℕ, ℝ → H d q m
  v : ℕ → ∀ m : ℕ, ℝ → H d q m
  source : ∀ m, ContinuousOn (f m) (Icc 0 T)
  initial : ∀ N m, u N m 0 = u₀ m
  smooth : ∀ N m, ContDiffOn ℝ ∞ (u N m) (Icc 0 T)
  continuous : ∀ N m, ContinuousOn (v N m) (Icc 0 T)
  compatible : ∀ N t, t ∈ Icc 0 T → Compatible (fun m => u N m t)
  compatible_v : ∀ N t, t ∈ Icc 0 T → Compatible (fun m => v N m t)
  deriv : ∀ N m t, t ∈ Icc 0 T → HasDerivWithinAt (u N m) (v N m t) (Icc 0 T) t
  projected : ∀ N m t, t ∈ Icc 0 T → h.solves (some N) m t (u N (m+1) t) (v N m t) (f m t)

namespace Sequence

variable (A : Sequence h u₀ f) {t : ℝ} {m : ℕ}

/-- The exact constant and order on the data in the theorem. -/
def majorant (_h : S.Bounded T lam Λ) (u₀ : ∀ m : ℕ, H d q m)
    (f : ∀ m : ℕ, ℝ → H d q m) (s : ℕ) : ℝ :=
  SupportBound.energyConstant d s T lam Λ (S.M T s) *
    (‖u₀ s‖ + ∫ r in (0:ℝ)..T, ‖f s r‖)

theorem lower_u (N m : ℕ) (ht : t ∈ Icc 0 T) :
    lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) (A.u N (m+1) t) = A.u N m t :=
  A.compatible N t ht m

theorem bound (hb : Energy h) (N : ℕ) (hm : 1 ≤ m) (ht : t ∈ Icc 0 T) :
    ‖A.u N m t‖ ≤ majorant h u₀ f m := by
  have hd (r) (hr : r ∈ Icc 0 T) := (A.deriv N m r hr).congr_of_mem
    (f₁ := fun s => lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) (A.u N (m+1) s))
    (fun s hs => A.compatible N s hs m) hr
  have H := hb (some N) m hm (A.smooth N (m+1)).continuousOn (A.continuous N m) (A.source m)
    hd (A.projected N m) t ht
  rw [A.lower_u N m ht,A.lower_u N m ⟨le_rfl,h.time.le⟩,A.initial] at H
  exact H

def error (N m : ℕ) (t : ℝ) : H d q m :=
  h.residual N m t (A.u N (m+1) t)

theorem error_continuous (N m : ℕ) : ContinuousOn (A.error N m) (Icc 0 T) :=
  h.residual_continuous N (h.principal_smooth m).continuousOn (A.smooth N (m+1)).continuousOn

theorem unprojected (N m : ℕ) (ht : t ∈ Icc 0 T) :
    h.solves none m t (A.u N (m+1) t) (A.v N m t) (f m t + A.error N m t) :=
  h.solves_residual (A.projected N m t ht)

theorem velocity_eq (N m : ℕ) (ht : t ∈ Icc 0 T) :
    A.v N m t = h.inverse m t (f m t + A.error N m t - h.principal m t (A.u N (m+1) t)) := by
  have he := A.unprojected N m ht
  rw [h.unprojected] at he
  rw [← he,add_sub_cancel_right,h.inverse_cancel m ht]

theorem difference (hb : Energy h) (N M : ℕ) (hm : 1 ≤ m)
    {a b : ℝ} (ha : ∀ r ∈ Icc 0 T, ‖A.error N m r‖ ≤ a)
    (hb' : ∀ r ∈ Icc 0 T, ‖A.error M m r‖ ≤ b) (ht : t ∈ Icc 0 T) :
    ‖A.u N m t - A.u M m t‖ ≤
      SupportBound.energyConstant d m T lam Λ (S.M T m) * (T * (a+b)) := by
  let U := A.u N (m+1) - A.u M (m+1)
  have he (r) (hr : r ∈ Icc 0 T) :
      lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) (U r) = A.u N m r - A.u M m r := by
    simp only [U,Pi.sub_apply,map_sub,A.lower_u N m hr,A.lower_u M m hr]
  have hd (r) (hr : r ∈ Icc 0 T) := ((A.deriv N m r hr).sub (A.deriv M m r hr)).congr_of_mem
    (f₁ := fun s => lower (by simp : (m:ℝ) ≤ ↑(m+1 : ℕ)) (U s)) he hr
  have hU : ContinuousOn U (Icc 0 T) :=
    (A.smooth N (m+1)).continuousOn.sub (A.smooth M (m+1)).continuousOn
  have H := hb none m hm hU ((A.continuous N m).sub (A.continuous M m))
    ((A.error_continuous N m).sub (A.error_continuous M m)) hd
    (fun r hr => h.solves_sub (A.unprojected N m hr) (A.unprojected M m hr)) t ht
  rw [he t ht,he 0 ⟨le_rfl,h.time.le⟩,A.initial,A.initial,sub_self,norm_zero,zero_add] at H
  exact H.trans (mul_le_mul_of_nonneg_left (difference_integral h.time.le
    (A.error_continuous N m) (A.error_continuous M m) ha hb')
    (SupportBound.energyConstant_pos d m T Λ h.positive (h.M_nonneg m)).le)

end Sequence
end Curvature.Wave.Convergence
