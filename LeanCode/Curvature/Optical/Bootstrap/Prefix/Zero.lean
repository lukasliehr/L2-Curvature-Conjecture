import Curvature.Optical.Bootstrap.Prefix.Singleton

/-!
# Sharp-prefix bounds on a singleton

The three cap sums use the original graph plane and inverse square
root frame. Every integral time norm vanishes. The literal supremum
in the area block norm keeps each prescribed initial class.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Heat (Profiles)
open Heat.Parameter (Time)
open Chart (Form Lin)
open Tensor (ofBilinear oneFormEquiv)
open NormalFoliation (spatialD spaceL)

namespace Initial

variable {K₀ : ℝ} {σ : Sign} {w₀ : Sphere} (B : Initial K₀ σ w₀) (z : ℝ)

/-- The right hand side uses local spatial derivatives at the chosen
base point. These are derivatives of the smooth ambient extensions. -/
def cap : CapFields where
  χ y :=
    let x := B.face z y
    let J := (spaceL Space).comp (B.Z z y)
    ofBilinear (((B.localData x).chi (0,x)).bilinearComp J J).toBilinForm
  kP y :=
    let x := B.face z y
    ofBilinear (((B.localData x).k (0,x)).bilinearComp (B.Z z y) (B.Z z y)).toBilinForm
  kappa y :=
    let x := B.face z y
    let A := B.localData x
    (oneFormEquiv X).symm (((A.k (0,x) (A.N (0,x))).comp (B.Z z y)).toLinearMap)
  kappaBar y :=
    let x := B.face z y
    let A := B.localData x
    (oneFormEquiv X).symm (((A.k (0,x) (A.N (0,x)) -
      spatialD (Real.log ∘ A.n) (0,x)).comp (B.Z z y)).toLinearMap)
  zeta y :=
    let x := B.face z y
    let A := B.localData x
    (oneFormEquiv X).symm (((A.k (0,x) (A.N (0,x)) +
      spatialD (Real.log ∘ A.b) (0,x)).comp (B.Z z y)).toLinearMap)
  defect y := let x := B.face z y; (B.localData x).defect (0,x)
  db y :=
    let x := B.face z y
    (oneFormEquiv X).symm (((spatialD (Real.log ∘ (B.localData x).b) (0,x)).comp
      (B.Z z y)).toLinearMap)
  n y := let x := B.face z y; (B.localData x).n (0,x)
  w y :=
    let x := B.face z y
    (oneFormEquiv X).symm (((spatialD (B.localData x).tau (0,x)).comp (B.Z z y)).toLinearMap)
  mass y := let x := B.face z y; (B.localData x).mass (0,x)

def Oriented : Prop :=
  ∀ y, let x := B.face z y
    let p : Event := (0,x)
    let e := Root.frame (B.P z) y
    let A := B.localData x
    Bel.volume (B.atZero x).flat B.o
      ![A.T p,A.V p,(0,B.Z z y (e 0)),(0,B.Z z y (e 1))] = 1

def spatialLength (x : Space) := (B.localData x).gradientLength (B.localData x).n (0,x)
def normalTime (x : Space) :=
  fderiv ℝ (B.localData x).n (0,x) ((B.localData x).T (0,x))

def lapseSize :=
  (⨆ x, ENNReal.ofReal (B.spatialLength x)) +
    (eLpNorm (fun y => B.spatialLength (B.face z y)) 2 (B.P z).μ +
    eLpNorm (fun y => (B.atZero (B.face z y)).hessianLength) 2 (B.P z).μ +
    eLpNorm (fun y => B.normalTime (B.face z y)) 4 (B.P z).μ)

structure Bounds (p : Profiles) (η : ℝ) : Prop where
  oriented : B.Oriented z
  cap : CapFields.Bounds (B.P z) (B.cap z) p η
  lapse : B.lapseSize z ≤ ENNReal.ofReal (K₀*η)

end Initial

/-- All branch germs describe the same oriented normal product on the
singleton. The two-jets also agree between signs and directions. -/
structure Zero (p : Profiles) (K₀ η : ℝ) where
  branch : ∀ σ w₀, Initial K₀ σ w₀
  lapse : ∀ σ w₀ σ' w₀' x, JetEq 2 ((branch σ w₀).localData x).n
    ((branch σ' w₀').localData x).n (0,x)
  metric : ∀ σ w₀ σ' w₀' x, JetEq 2 ((branch σ w₀).localData x).g
    ((branch σ' w₀').localData x).g (0,x)
  orientation : ∀ σ w₀ σ' w₀', (branch σ w₀).o = (branch σ' w₀').o
  bounds : ∀ σ w₀ z, (branch σ w₀).Bounds z p η

namespace Zero

theorem time : Sharp.time 0 = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [Sharp.time_mass,ENNReal.ofReal_zero]

theorem slab : Sharp.slab 0 = 0 := by rw [Sharp.slab,time,Measure.zero_prod]

variable {E : Type*} [NormedAddCommGroup E]

theorem bulk (u : PlaneEvent → E) (p : ℝ≥0∞) : eLpNorm u p (Sharp.slab 0) = 0 := by
  simp [slab]

theorem mixed (u : PlaneEvent → E) (p q : ℝ≥0∞) : Sharp.xt 0 p q u = 0 := by
  simp [Sharp.xt,time]

theorem ray (u : PlaneEvent → E) : Sharp.Q 0 u = 0 := mixed _ _ _

theorem literal (f : Time 0 → ℝ≥0∞) : (⨆ t, f t) = f ⟨0,le_rfl,le_rfl⟩ := by
  refine le_antisymm (iSup_le fun t => ?_) (le_iSup _ _)
  have he : t = ⟨0,le_rfl,le_rfl⟩ := Subtype.ext (le_antisymm t.property.2 t.property.1)
  exact (congrArg f he).le

end Zero
end Curvature.Optical.Bootstrap
