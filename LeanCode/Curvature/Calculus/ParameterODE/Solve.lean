import Curvature.Calculus.ParameterODE.Paths

/-!
# The solution operator as a smooth function of the coefficient path

`st:fm043-1:parameter-ode`. A bounded inverse on the full path space
supplies the solution at all times. No common bound over the parameter
domain is needed.
-/

open Filter Metric Set Curvature.Optical Curvature.Parabolic Curvature.CurveIntegral
open scoped ContDiff Topology

noncomputable section

namespace Curvature.ParameterODE

variable {a b : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def solvePath (q : Icc a b) (A : Path a b (Y →L[ℝ] Y)) (y : Y) : Path a b Y :=
  (volterraEquiv q A).symm (constantPath a b y)

theorem solvePath_smooth (q : Icc a b) (y : Y) :
    ContDiff ℝ ∞ (fun A => solvePath q A y) := by
  let L : Path a b (Y →L[ℝ] Y) →L[ℝ] Path a b Y →L[ℝ] Path a b Y := coefficientMap
  let P : Path a b Y →L[ℝ] Path a b Y := primitive (q.property.1.trans q.property.2) q
  let T (A : Path a b (Y →L[ℝ] Y)) := (volterraEquiv q A).toContinuousLinearMap
  have hc : ContDiff ℝ ∞ L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Path a b (Y →L[ℝ] Y))
      (F := Path a b Y →L[ℝ] Path a b Y) L
  have ht : ContDiff ℝ ∞ T :=
    (contDiff_const (c := (1 : Path a b Y →L[ℝ] Path a b Y))).sub
      ((contDiff_const (c := P)).clm_comp hc)
  have hi : ContDiff ℝ ∞ (fun A => (T A).inverse) := by
    refine contDiff_iff_contDiffAt.mpr fun A => ?_
    have he : (T A).IsInvertible := ⟨volterraEquiv q A, rfl⟩
    exact he.contDiffAt_map_inverse.comp A ht.contDiffAt
  have he : (fun A => solvePath q A y) =
      fun A => (T A).inverse (constantPath a b y) := by
    funext A
    rw [show T A = _ from rfl, ContinuousLinearMap.inverse_equiv]
    rfl
  rw [he]
  exact hi.clm_apply contDiff_const

theorem solvePath_iff (q : Icc a b) (A : Path a b (Y →L[ℝ] Y)) (y : Y) (u : Path a b Y) :
    u = solvePath q A y ↔
      u q = y ∧ ∀ t : Icc a b, HasDerivWithinAt (extend (q.property.1.trans q.property.2) u)
        (A t (u t)) (Icc a b) t := by
  rw [solvePath, ContinuousLinearEquiv.eq_symm_apply]
  rw [show constantPath a b y = ContinuousMap.const (Icc a b) y from rfl]
  simpa only [map_zero, add_zero, ContinuousMap.zero_apply] using
    volterra_iff (q.property.1.trans q.property.2) q A 0 u y

def coeff (a b : ℝ) (A : ℝ → Y →L[ℝ] Y) : Path a b (Y →L[ℝ] Y) :=
  ContinuousMap.mkD (fun t => A t) 0

def start (hab : a ≤ b) : Icc a b := ⟨a, le_rfl, hab⟩

def solve (hab : a ≤ b) (A : ℝ → Y →L[ℝ] Y) (y : Y) (t : ℝ) :=
  extend hab (solvePath (start hab) (coeff a b A) y) t

omit [CompleteSpace Y] in
theorem coeff_apply {A : ℝ → Y →L[ℝ] Y} (ha : ContinuousOn A (Icc a b)) (t : Icc a b) :
    coeff a b A t = A t := by
  rw [coeff, ContinuousMap.mkD_of_continuous (show Continuous (fun t : Icc a b => A t) from continuousOn_iff_continuous_restrict.mp ha)]
  rfl

theorem solve_initial (hab : a ≤ b) (A : ℝ → Y →L[ℝ] Y) (y : Y) : solve hab A y a = y := by
  change solve hab A y (start hab) = y
  rw [solve, extend_coe]
  exact ((solvePath_iff _ _ _ _).mp rfl).1

theorem solve_derivative (hab : a ≤ b) {A : ℝ → Y →L[ℝ] Y}
    (ha : ContinuousOn A (Icc a b)) (y : Y) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (solve hab A y) (A t (solve hab A y t)) (Icc a b) t := by
  let u := solvePath (start hab) (coeff a b A) y
  have he := ((solvePath_iff (start hab) (coeff a b A) y u).mp rfl).2 ⟨t,ht⟩
  rw [coeff_apply ha] at he
  have h : solve hab A y t = u ⟨t,ht⟩ := extend_coe hab u ⟨t,ht⟩
  rw [h]
  exact he

theorem solve_unique (hab : a ≤ b) {A : ℝ → Y →L[ℝ] Y}
    (ha : ContinuousOn A (Icc a b)) {y : Y} {u : ℝ → Y}
    (hu : u a = y) (hd : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)) (Icc a b) t) :
    EqOn u (solve hab A y) (Icc a b) := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
  let v : Path a b Y := ⟨_, continuousOn_iff_continuous_restrict.mp hc⟩
  have hv : EqOn (extend hab v) u (Icc a b) := fun t ht => extend_coe hab v ⟨t, ht⟩
  have he : v = solvePath (start hab) (coeff a b A) y := by
    refine (solvePath_iff _ _ _ _).mpr ⟨hu, fun t => ?_⟩
    rw [coeff_apply ha]
    exact (hd t t.property).congr hv (hv t.property)
  intro t ht
  rw [solve, ← he]
  exact (hv ht).symm

end Curvature.ParameterODE
