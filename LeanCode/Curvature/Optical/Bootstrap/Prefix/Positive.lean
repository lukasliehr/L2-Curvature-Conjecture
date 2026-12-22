import Curvature.Optical.Bootstrap.Prefix.Fields

/-!
# Sharp-prefix bounds on each transported level

Definition `st:fd112-2:prefix`, positive duration. The continuity
hypothesis uses Cartesian slot insertions. The five flux terms use
the actual metric lengths with measure n J dt dy. Distinct named
fields have independent assertions even when their values agree.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Sharp.Frame (SlabField basis)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Heat (Profiles)
open Heat.Parameter (Time)
open Tensor (oneFormEquiv)

def ClassicalPath {s : ℝ} {E : Type*} [NormedAddCommGroup E] (u : PlaneEvent → E) : Prop :=
  ∃ v : Time s → Lp E 2 (volume : Measure X), Continuous v ∧
    ∀ t : Time s, ⇑(v t) =ᵐ[volume] (fun y => u (t,y))

def cartesian {q : ℕ} (F : SlabField 0 q) (z : PlaneEvent) :=
  Sharp.Frame.components basis 0 q (F z)

namespace Branch

variable {K₀ s : ℝ} {σ : Sign} {w₀ : Sphere} (B : Branch K₀ s σ w₀) (z : ℝ)

open scoped Classical in
def sigma (q : PlaneEvent) : ℝ :=
  if hq : q ∈ ClosedData.cylinder 0 s X then
    let G := B.geometry z
    letI := tangent_finite 𝓘(ℝ,Space) (G.Φ q).2
    let S := B.d.screen (G.Φ q) (G.mem hq)
    Contraction.scalar S (Bel.leftDual S.flat (B.o.fibre (G.Φ q)) (B.d.cutCurvature (G.Φ q)))
  else 0

def betaBar : SlabField 0 1 := fun q =>
  let G := B.geometry z
  (oneFormEquiv X).symm ((1/2:ℝ) •
    ((Bel.firstPair (G.curvature q) (G.incoming q) (G.outgoing q)).flip
      (G.incoming q)).comp (G.columns q).toLinearMap)

theorem betaBar_apply (q : PlaneEvent) (v : X) :
    let G := B.geometry z
    oneFormEquiv X (B.betaBar z q) v =
    (1/2) * Bel.value (G.curvature q) (G.columns q v) (G.incoming q)
      (G.incoming q) (G.outgoing q) := by
  dsimp only [betaBar]
  rw [LinearEquiv.apply_symm_apply]
  rfl

structure ContinuousLists : Prop where
  alpha : ClassicalPath (s := s) (cartesian (B.geometry z).α)
  beta : ClassicalPath (s := s) (cartesian (B.geometry z).β)
  rho : ClassicalPath (s := s) (B.geometry z).ρ
  sigma : ClassicalPath (s := s) (B.sigma z)
  betaBar : ClassicalPath (s := s) (cartesian (B.betaBar z))

def areaSlab := (Sharp.slab s).withDensity fun q => ENNReal.ofReal ((B.geometry z).J q)

def measure := Sharp.Frame.densityMeasure (B.areaSlab z) (B.geometry z).n

def flux :=
  let G := B.geometry z
  let μ := B.measure z
  eLpNorm (G.length G.α) 2 μ + eLpNorm (G.length G.β) 2 μ +
    eLpNorm G.ρ 2 μ + eLpNorm (B.sigma z) 2 μ + eLpNorm (G.length (B.betaBar z)) 2 μ

def rays :=
  let H := B.chart z
  H.Q H.χ + H.Q (scalarField (B.geometry z).defect) + H.Q H.kappaBar + H.Q H.zeta

structure Bounds (p : Profiles) (h η : ℝ) : Prop where
  oriented : B.Oriented z
  cap : CapFields.Bounds (B.P₀ z) (B.cap z) p η
  continuous : B.ContinuousLists z
  chi : (B.chart z).E₁ (B.chart z).χ ≤ ENNReal.ofReal (K₀*η)
  zeta : (B.chart z).E₁ (B.chart z).zeta ≤ ENNReal.ofReal (K₀*η)
  kappa : (B.chart z).E₁ (B.chart z).kappa ≤ ENNReal.ofReal (K₀*η)
  kappaBar : (B.chart z).E₁ (B.chart z).kappaBar ≤ ENNReal.ofReal (K₀*η)
  defect : (B.chart z).E₁ (scalarField (B.geometry z).defect) ≤ ENNReal.ofReal (K₀*η)
  kP : (B.chart z).E₁ (B.chart z).kP ≤ ENNReal.ofReal (K₀*η)
  strong_chi : Sharp.xt s 2 ⊤ ((B.chart z).length (B.chart z).χ) ≤ ENNReal.ofReal (K₀*η)
  strong_zeta : Sharp.xt s 2 ⊤ ((B.chart z).length (B.chart z).zeta) ≤ ENNReal.ofReal (K₀*η)
  flux : B.flux z ≤ ENNReal.ofReal (K₀*η)
  lapse : B.lapseSize z ≤ ENNReal.ofReal (K₀*η)
  rays : B.rays z ≤ ENNReal.ofReal h

end Branch

/-- All signs and directions refer to the same oriented normal
product. Only values on the closed interval enter this comparison. -/
structure Positive (p : Profiles) (K₀ h η s : ℝ) where
  branch : ∀ σ w₀, Branch K₀ s σ w₀
  lapse : ∀ σ w₀ σ' w₀', EqOn (branch σ w₀).d.ambient.n
    (branch σ' w₀').d.ambient.n (ClosedData.cylinder 0 s Space)
  metric : ∀ σ w₀ σ' w₀', EqOn (branch σ w₀).d.ambient.h
    (branch σ' w₀').d.ambient.h (Icc 0 s)
  orientation : ∀ σ w₀ σ' w₀', ∀ q ∈ ClosedData.cylinder 0 s Space,
    (branch σ w₀).o.fibre q = (branch σ' w₀').o.fibre q
  bounds : ∀ σ w₀ z, (branch σ w₀).Bounds z p h η

end Curvature.Optical.Bootstrap
