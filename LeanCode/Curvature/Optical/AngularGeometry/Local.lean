import Curvature.Optical.AngularGeometry.Connection
import Curvature.Optical.AngularGeometry.Jet

/-!
# A family of positive optical functions in one chart

The coordinate form of `st:fm114-1:geometry`. The time covector is constant and the
unit normal is dual to it. The phase family solves the null equation at every angle.
Metric compatibility and the symmetric Hessians of time and phase give the laws of
the optical one-jet at every point, including the points of an included cap.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)

/-- Coordinate data of an optical family with parameter space `Θ`. -/
structure LocalOptics (V Θ : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] extends LocalMetric V Θ where
  n : V → ℝ
  τ : V →L[ℝ] ℝ
  T : V → V
  u : V × Θ → ℝ
  smooth_n : ContDiffOn ℝ ∞ n toPatch.K
  smooth_T : ContDiffOn ℝ ∞ T toPatch.K
  smooth_u : toPatch.Smooth u
  positive : ∀ z ∈ toPatch.K, 0 < n z
  unit : ∀ z ∈ toPatch.K, g z (T z) (T z) = -1
  lower : ∀ z ∈ toPatch.K, ∀ X, g z (T z) X = -(n z * τ X)
  rising : ∀ q ∈ toPatch.R, 0 < toPatch.D u q (T q.1)
  null : ∀ q ∈ toPatch.R, toPatch.D u q ((g q.1).inverse (toPatch.D u q)) = 0

namespace LocalOptics

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (P : LocalOptics V Θ) {q : V × Θ} (ϑ : Θ)

omit [CompleteSpace V]

abbrev R : Set (V × Θ) := P.toPatch.R
abbrev Smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V × Θ → F) : Prop :=
  P.toPatch.Smooth f
abbrev D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V × Θ → F) (q : V × Θ) :
    V →L[ℝ] F := P.toPatch.D f q
abbrev cov (Y : V × Θ → V) (q : V × Θ) : V →L[ℝ] V := P.toLocalMetric.cov Y q

/-- The time normal, constant in the angle. -/
def Tq (q : V × Θ) : V := P.T q.1
/-- The null lapse `b = (Tu)⁻¹`. -/
def b (q : V × Θ) : ℝ := (P.D P.u q (P.T q.1))⁻¹
/-- The generator, equal to `-b` times the spacetime gradient of the phase. -/
def L (q : V × Θ) : V := -(P.b q) • (P.g q.1).inverse (P.D P.u q)
/-- The unit normal of the cuts in the slice, equal to `-b∇u`. -/
def N (q : V × Θ) : V := P.L q - P.T q.1
def logn (q : V × Θ) : ℝ := Real.log (P.n q.1)
def logb (q : V × Θ) : ℝ := Real.log (P.b q)

/-- All first order data of the family at a point and an angle. -/
def jet (q : V × Θ) : Jet V where
  g := P.g q.1
  T := P.T q.1
  N := P.N q
  DT := P.cov P.Tq q
  DL := P.cov P.L q
  dn := P.D P.logn q
  db := P.D P.logb q

theorem jet_L (q : V × Θ) : (P.jet q).L = P.L q := by simp [Jet.L,jet,N]

variable {P}

theorem smooth_Tq : P.Smooth P.Tq := .lift P.smooth_T

theorem smooth_nq : P.Smooth (fun q => P.n q.1) := .lift P.smooth_n

theorem smooth_logn : P.Smooth P.logn := smooth_nq.log fun _ hq => (P.positive _ hq.1).ne'

theorem b_pos (hq : q ∈ P.R) : 0 < P.b q := inv_pos.mpr (P.rising q hq)

theorem smooth_b : P.Smooth P.b :=
  Patch.Smooth.inv (P.smooth_u.D.apply smooth_Tq) fun q hq => (P.rising q hq).ne'

theorem smooth_logb : P.Smooth P.logb := smooth_b.log fun _ hq => (b_pos hq).ne'

theorem L_lower (hq : q ∈ P.R) (X : V) : P.g q.1 (P.L q) X = -(P.b q * P.D P.u q X) := by
  rw [L,map_smul,(P.invertible _ hq.1).self_apply_inverse,smul_apply,smul_eq_mul,neg_mul]

theorem b_rise (hq : q ∈ P.R) : P.b q * P.D P.u q (P.T q.1) = 1 :=
  inv_mul_cancel₀ (P.rising q hq).ne'

theorem LT (hq : q ∈ P.R) : P.g q.1 (P.L q) (P.T q.1) = -1 := by rw [L_lower hq,b_rise hq]

theorem LL (hq : q ∈ P.R) : P.g q.1 (P.L q) (P.L q) = 0 := by
  rw [L_lower hq]
  simp only [L,map_smul,P.null q hq,smul_zero,mul_zero,neg_zero]

variable [CompleteSpace V]

theorem smooth_L : P.Smooth P.L :=
  smooth_b.neg.smul ((Patch.Smooth.lift P.toLocalMetric.smooth_inverse).apply P.smooth_u.D)

theorem smooth_N : P.Smooth P.N := smooth_L.sub smooth_Tq

omit [CompleteSpace V] in
/-- Symmetry of the Hessian of time. -/
theorem time_symm (hq : q ∈ P.R) (X Y : V) :
    P.g q.1 (P.cov P.Tq q X) Y - P.D P.logn q X * P.g q.1 (P.T q.1) Y =
      P.g q.1 (P.cov P.Tq q Y) X - P.D P.logn q Y * P.g q.1 (P.T q.1) X := by
  have hs (X Y : V) : P.g q.1 (P.cov P.Tq q X) Y - P.D P.logn q X * P.g q.1 (P.T q.1) Y =
      -P.g q.1 (P.T q.1) (P.Γ q.1 X Y) := by
    have hc := LocalMetric.compatible (P := P.toLocalMetric) smooth_Tq (.const Y) hq X
    have he : P.D (fun q => P.g q.1 (P.Tq q) Y) q X = -(P.D (fun q => P.n q.1) q X * P.τ Y) := by
      have h₁ : P.D (fun q => P.g q.1 (P.Tq q) Y) q = P.D (fun q => -(P.n q.1 * P.τ Y)) q :=
        Patch.D_congr (fun w hw => P.lower _ hw.1 Y) hq
      rw [h₁,D,Patch.D_neg (smooth_nq.mul (.const _)) hq,neg_apply,
        Patch.D_mul smooth_nq (.const _) hq,Patch.D_const]
      simp
    have hl : P.D P.logn q X * P.n q.1 = P.D (fun q => P.n q.1) q X := by
      have hh := Patch.D_log smooth_nq hq (P.positive _ hq.1).ne'
      change P.toPatch.D (fun q => Real.log (P.n q.1)) q X * _ = _
      rw [hh,smul_apply,smul_eq_mul,mul_comm,← mul_assoc,mul_inv_cancel₀ (P.positive _ hq.1).ne',
        one_mul]
    rw [LocalMetric.cov_const] at hc
    change P.D (fun q => P.g q.1 (P.Tq q) Y) q X = _ at hc
    rw [he] at hc
    rw [P.lower _ hq.1 Y]
    change P.g q.1 (P.toLocalMetric.cov P.Tq q X) Y - _ = -P.g q.1 (P.Tq q) (P.Γ q.1 X Y)
    linear_combination -hc + P.τ Y * hl
  rw [hs,hs,LocalMetric.Γ_symm hq]

/-- Symmetry of the Hessian of the phase. -/
theorem phase_symm (hq : q ∈ P.R) (X Y : V) :
    P.g q.1 (P.cov P.L q X) Y - P.D P.logb q X * P.g q.1 (P.L q) Y =
      P.g q.1 (P.cov P.L q Y) X - P.D P.logb q Y * P.g q.1 (P.L q) X := by
  have hs (X Y : V) : P.g q.1 (P.cov P.L q X) Y - P.D P.logb q X * P.g q.1 (P.L q) Y =
      -(P.b q * P.D (P.D P.u) q X Y) - P.g q.1 (P.L q) (P.Γ q.1 X Y) := by
    have hc := LocalMetric.compatible (P := P.toLocalMetric) smooth_L (.const Y) hq X
    have he : P.D (fun q => P.g q.1 (P.L q) Y) q X =
        -(P.D P.b q X * P.D P.u q Y + P.b q * P.D (P.D P.u) q X Y) := by
      have h₁ : P.D (fun q => P.g q.1 (P.L q) Y) q = P.D (fun q => -(P.b q * P.D P.u q Y)) q :=
        Patch.D_congr (fun w hw => L_lower hw Y) hq
      rw [h₁,D,Patch.D_neg (smooth_b.mul (P.smooth_u.D.at Y)) hq,neg_apply,
        Patch.D_mul smooth_b (P.smooth_u.D.at Y) hq,Patch.D_at P.smooth_u.D hq]
    have hl : P.D P.logb q X * P.b q = P.D P.b q X := by
      have hh := Patch.D_log smooth_b hq (b_pos hq).ne'
      change P.toPatch.D (fun q => Real.log (P.b q)) q X * _ = _
      rw [hh,smul_apply,smul_eq_mul,mul_comm,← mul_assoc,mul_inv_cancel₀ (b_pos hq).ne',one_mul]
    rw [LocalMetric.cov_const] at hc
    change P.D (fun q => P.g q.1 (P.L q) Y) q X = _ at hc
    rw [he] at hc
    rw [L_lower hq Y]
    change P.g q.1 (P.toLocalMetric.cov P.L q X) Y - _ = _ - P.g q.1 (P.L q) (P.Γ q.1 X Y)
    linear_combination -hc + P.D P.u q Y * hl
  rw [hs,hs,LocalMetric.Γ_symm hq,show P.D (P.D P.u) q X Y = P.D (P.D P.u) q Y X from
    P.smooth_u.second_symm hq X Y]

theorem laws (hq : q ∈ P.R) : (P.jet q).Laws := by
  have hTT := P.unit _ hq.1
  have hLT := LT hq
  have hLL := LL hq
  have hs := P.symm _ hq.1
  have hTL : P.g q.1 (P.T q.1) (P.L q) = -1 := by rw [hs]; exact hLT
  have hDT (X : V) : P.g q.1 (P.cov P.Tq q X) (P.T q.1) = 0 := by
    have hc := LocalMetric.compatible (P := P.toLocalMetric) smooth_Tq smooth_Tq hq X
    have he : P.D (fun q => P.g q.1 (P.Tq q) (P.Tq q)) q = P.D (fun _ => (-1:ℝ)) q :=
      Patch.D_congr (fun w hw => P.unit _ hw.1) hq
    have h0 : P.D (fun q => P.g q.1 (P.Tq q) (P.Tq q)) q X = 0 := by
      rw [he,D,Patch.D_const]; rfl
    change P.D (fun q => P.g q.1 (P.Tq q) (P.Tq q)) q X = _ at hc
    rw [h0,hs (P.Tq q)] at hc
    change P.g q.1 (P.toLocalMetric.cov P.Tq q X) (P.Tq q) = 0
    linarith
  have hDL (X : V) : P.g q.1 (P.cov P.L q X) (P.L q) = 0 := by
    have hc := LocalMetric.compatible (P := P.toLocalMetric) smooth_L smooth_L hq X
    have he : P.D (fun q => P.g q.1 (P.L q) (P.L q)) q = P.D (fun _ => (0:ℝ)) q :=
      Patch.D_congr (fun w hw => LL hw) hq
    have h0 : P.D (fun q => P.g q.1 (P.L q) (P.L q)) q X = 0 := by
      rw [he,D,Patch.D_const]; rfl
    change P.D (fun q => P.g q.1 (P.L q) (P.L q)) q X = _ at hc
    rw [h0,hs (P.L q)] at hc
    change P.g q.1 (P.toLocalMetric.cov P.L q X) (P.L q) = 0
    linarith
  have hDLT (X : V) : P.g q.1 (P.cov P.L q X) (P.T q.1) = -P.g q.1 (P.cov P.Tq q X) (P.L q) := by
    have hc := LocalMetric.compatible (P := P.toLocalMetric) smooth_L smooth_Tq hq X
    have he : P.D (fun q => P.g q.1 (P.L q) (P.Tq q)) q = P.D (fun _ => (-1:ℝ)) q :=
      Patch.D_congr (fun w hw => LT hw) hq
    have h0 : P.D (fun q => P.g q.1 (P.L q) (P.Tq q)) q X = 0 := by
      rw [he,D,Patch.D_const]; rfl
    change P.D (fun q => P.g q.1 (P.L q) (P.Tq q)) q X = _ at hc
    rw [h0,hs (P.L q)] at hc
    change P.g q.1 (P.toLocalMetric.cov P.L q X) (P.Tq q) = _
    linarith
  exact {
    symm := hs
    invertible := P.invertible _ hq.1
    TT := hTT
    NN := by
      simp only [jet,N,map_sub,sub_apply,hTT,hLT,hLL,hTL]
      norm_num
    TN := by
      simp only [jet,N,map_sub,hTT,hTL]
      norm_num
    DT_T := hDT
    DL_L := fun X => by rw [jet_L]; exact hDL X
    DL_T := fun X => by
      rw [Jet.k_apply]
      simp only [jet,N,map_sub,hDT,sub_zero]
      exact hDLT X
    time := time_symm hq
    optical := fun X Y => by
      rw [jet_L]
      exact phase_symm hq X Y }

end LocalOptics
end Curvature.Optical.AngularGeometry
