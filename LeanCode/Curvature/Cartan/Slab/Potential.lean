import Curvature.Connection.Entries

/-!
# Matrix potentials and spatial curl

Definition 122.7 (`st:cartan-wave:slab`), item (5). The derivatives in
the curl are scalar derivatives of matrix entries. The fixed Lorentz
row signs commute with all these derivatives.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan
open Connection (Setting Mat Skew lower)

theorem lower_lorentz (U : Mat) : lower U = WeylArray.lorentz * U := by
  ext i j
  rw [WeylArray.lorentz, Matrix.diagonal_mul]
  rfl

theorem skew_lorentz_iff (U : Mat) :
    Skew U ↔ (WeylArray.lorentz * U).transpose = -(WeylArray.lorentz * U) := by
  rw [← lower_lorentz]
  constructor
  · intro h
    ext i j
    exact h j i
  · intro h i j
    exact congrArg (fun V : Mat => V j i) h

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}

/-- Any such triple is allowed. No differential equation or gauge
condition is placed on the potential. -/
structure Potential (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  B : Spatial → M → Mat
  smooth : ∀ l i j, SmoothScalar I (fun p => B l p i j)
  skew : ∀ l p, Skew (B l p)

namespace Potential

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} (P : Potential I M) (C : Setting I g t)

def phi (m l : Spatial) := Connection.matrix (Connection.D I (C.e m.succ)) (P.B l)

def curl (i : Spatial) (p : M) : Mat :=
  ∑ m, ∑ l, WeylArray.epsilon i m l • P.phi C m l p

def error (i : Spatial) (p : M) : Mat := C.A i.succ p - P.curl C i p

theorem phi_entry (m l : Spatial) (i j : Slot) (p : M) :
    P.phi C m l p i j = C.d (fun q => P.B l q i j) p m := rfl

theorem curl_entry (i : Spatial) (u v : Slot) (p : M) :
    P.curl C i p u v = ∑ m, ∑ l, WeylArray.epsilon i m l * C.d (fun q => P.B l q u v) p m := by
  simp only [curl, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, phi_entry]

theorem smooth_phi (m l : Spatial) (u v : Slot) :
    SmoothScalar I (fun p => P.phi C m l p u v) :=
  (P.smooth l u v).directional (C.smooth m.succ)

theorem smooth_curl (i : Spatial) (u v : Slot) :
    SmoothScalar I (fun p => P.curl C i p u v) := by
  simp only [curl, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact SmoothScalar.sum _ fun m => SmoothScalar.sum _ fun l =>
    (SmoothScalar.constant (WeylArray.epsilon i m l)).mul (P.smooth_phi C m l u v)

theorem smooth_error (i : Spatial) (u v : Slot) :
    SmoothScalar I (fun p => P.error C i p u v) :=
  (C.smooth_A i.succ u v).sub (P.smooth_curl C i u v)

theorem skew_phi (m l : Spatial) (p : M) : Skew (P.phi C m l p) :=
  Connection.word_skew [C.e m.succ] (P.skew l) p

theorem skew_curl (i : Spatial) (p : M) : Skew (P.curl C i p) := by
  intro u v
  simp only [lower, Matrix.of_apply, curl, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by
    have H := congrArg (WeylArray.epsilon i m l * ·) (P.skew_phi C m l p u v)
    simp only [lower, Matrix.of_apply] at H
    linear_combination H

theorem skew_error (i : Spatial) (p : M) : Skew (P.error C i p) := by
  intro u v
  have ha := C.skew p (C.e i.succ p) u v
  have hc := P.skew_curl C i p u v
  simp only [lower, Matrix.of_apply, error, Matrix.sub_apply, mul_sub, Setting.A] at ha hc ⊢
  linarith only [ha,hc]

end Potential
end Curvature.Cartan
