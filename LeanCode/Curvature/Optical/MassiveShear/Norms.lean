import Curvature.Optical.AngularGeometry.SphereAngles
import Curvature.Optical.Hodge.Analysis.Spaces
import Curvature.Optical.Massive.Data.Blocks
import Curvature.Optical.Massive.Setting
import Curvature.Optical.MassiveShear.Frame

/-!
# The norms of the prepared family

For `st:a19-massive-shear:setting`. The norms of functions of the slab are read along the chart of
a face. Sectional and face norms use `dA` and `dt dA`, the mixed norms use `dy` and `dt`, and the
suprema over the time are over all sections, the caps included. Tensors have their fibre norms,
and lists have sums. The Fourier norms use the components in the parallel frame, the cap norm is
the interpolation norm for the area pairing, and `ℬ⁰` is the sum of suprema of the heat blocks.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Face

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space ChartPlane planeAt)
open Heat.Parameter (Time)
open Massive (Family atTime)
open PhaseSlab (chiHat tau)
open Sharp (X)
open Sharp.Frame (ListSpace)

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ)

/-- The fibre norm of a covariant screen tensor field, as a function on the slab. -/
def _root_.Curvature.Optical.MassiveShear.Geometry.mag (G : Geometry S) (θ : Sphere) {r : ℕ}
    (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) (p : ℝ × Space) : ℝ := G.phase.size p θ (T p)

/-- The length of `A = d_ωN[ϑ]`, as a function on the slab. -/
def _root_.Curvature.Optical.MassiveShear.Geometry.speed (G : Geometry S) {θ : Sphere}
    (ϑ : planeAt θ) (p : ℝ × Space) : ℝ := G.slab.length p (G.phase.W p θ (direction θ ϑ)).2

/-- The norm of `L^p(P_t,dA)` at the time t. -/
def leaf (p : ℝ≥0∞) (g : ℝ × Space → ℝ) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun y => g (F.Φ (t,y))) p (F.setting.area t)

/-- The norm of `L^∞_t(L² ∩ L⁴)`, over all sections. -/
def sectional (g : ℝ × Space → ℝ) : ℝ≥0∞ := ⨆ t ∈ Icc 0 S, (F.leaf 2 g t + F.leaf 4 g t)

/-- The norm of `L^p(H,dt dA)`. -/
def bulk (p : ℝ≥0∞) (g : ℝ × Space → ℝ) : ℝ≥0∞ :=
  eLpNorm (g ∘ F.Φ) p (CutTrace.areaSlab F.setting)

/-- The norm of `L²_y L^∞_t`. -/
def rayMax (g : ℝ × Space → ℝ) : ℝ≥0∞ := Sharp.xt S 2 ⊤ (g ∘ F.Φ)

/-- The norm `Q` of `L^∞_y L²_t`. -/
def rayQ (g : ℝ × Space → ℝ) : ℝ≥0∞ := Sharp.Q S (g ∘ F.Φ)

/-- The norm `𝒩₁(T) = ‖T,d_PT,D_LT‖_{L²(H)}` of a covariant screen tensor field. -/
def energy {r : ℕ} (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) : ℝ≥0∞ :=
  F.bulk 2 (G.mag θ T) + F.bulk 2 (G.mag θ (G.phase.nabla θ T)) +
    F.bulk 2 (G.mag θ fun p => G.phase.DP θ T p (G.phase.L p θ))

open scoped Classical in
/-- The norm of `H^{1/2}(P₀)` in the area pairing of the cap. -/
def capHalf {r : ℕ} (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) : ℝ≥0∞ :=
  if h : MemLp (fun y => F.comp T (0,y)) 2 (F.setting.area 0) then
    F.setting.HsSize F.setting.initial (1/2) (h.toLp _) else ⊤

/-- The supremum over all sections of the `H^{-1/2}_y` norms of a function. -/
def negative (g : ℝ × Space → ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 S, CutTrace.size (-(1/2)) fun y => g (F.Φ (t,y))

/-- The supremum over all sections of the `H^{-1/2}_y` norms of the frame components of a
one-form. -/
def negativeOne (a : ℝ × Space → (ℝ × Space) →L[ℝ] ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 S, CutTrace.listSize (-(1/2)) fun i y => a (F.Φ (t,y)) (F.E (t,y) i)

/-- The transported planes of a face with the slice bounds. -/
def family {K h η : ℝ} (hs : ∀ t, (atTime F.setting t).Bounds K h η) (hc : h + η ≤ (2*K)⁻¹) :
    Family K h η S where
  time := G.time
  slice t := ⟨⟨atTime F.setting t,hs t⟩,hc⟩
  g := F.setting.γ
  e := F.e
  metric := F.setting.γ_smooth
  smooth := F.parallel.smooth
  g_eq _ _ := rfl
  e_eq _ := rfl

/-- The component list of a covariant screen tensor field on the closed time interval. -/
def list {r : ℕ} (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) (q : Time S × X) : ListSpace r :=
  F.comp T (q.1.val,q.2)

/-- The norm `ℬ⁰`, the sum of the suprema over all sections of the heat blocks. -/
def besov {K h η : ℝ} (hs : ∀ t, (atTime F.setting t).Bounds K h η) (hc : h + η ≤ (2*K)⁻¹)
    (prof : Heat.Profiles) {r : ℕ} (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) : ℝ≥0∞ :=
  (F.family hs hc).Y prof .sup (F.list T)

/-- The left side of item 2. -/
def ordinary : ℝ≥0∞ :=
  F.sectional (G.mag θ fun p => two (G.phase.jet p θ).chi) +
  F.sectional (G.mag θ fun p => two (G.phase.jet p θ).eta) +
  F.sectional (G.mag θ fun p => one (G.phase.jet p θ).zeta) +
  F.sectional (G.mag θ fun p => one (G.phase.jet p θ).kappa) +
  F.sectional (G.mag θ fun p => one (G.phase.jet p θ).U) +
  F.sectional (fun p => (G.phase.jet p θ).d) +
  F.sectional (fun p => (G.phase.jet p θ).nu) +
  F.energy (fun p => two (G.phase.jet p θ).chi) +
  F.energy (fun p => one (G.phase.jet p θ).zeta) +
  F.bulk 2 (G.mag θ fun p =>
    G.phase.DP θ (fun q => two (chiHat G.phase q θ)) p (G.phase.B p θ)) +
  F.rayMax (fun p => diff (Time.Domain.closedInterval G.pos) (fun q => tau G.phase q θ) p
    (G.phase.B p θ)) +
  F.capHalf (fun p => one (G.phase.jet p θ).zeta) +
  F.bulk ⊤ (fun p => G.slab.length p (G.slab.grad p G.slab.n)) +
  ⨆ t ∈ Icc 0 S, F.leaf 2 (G.mag θ fun p => one (G.phase.gradP θ (fun q => G.phase.b q θ) p)) t

/-- The `L²(H)` norms of the curvature components in item 3. -/
def curvature : ℝ≥0∞ :=
  F.bulk 2 (G.mag θ fun p => two (G.phase.alpha p θ)) +
  F.bulk 2 (G.mag θ fun p => one (G.phase.beta p θ)) +
  F.bulk 2 (fun p => G.phase.rho p θ) +
  F.bulk 2 (fun p => G.phase.sigma G.o p θ) +
  F.bulk 2 (G.mag θ fun p => one (betaBar G.phase p θ))

/-- The four `H^{-1/2}_y` norms of the curvature components in item 3. -/
def curvatureTrace : ℝ≥0∞ :=
  F.negative (fun p => G.phase.rho p θ) +
  F.negative (fun p => G.phase.sigma G.o p θ) +
  F.negativeOne (fun p => G.phase.beta p θ) +
  F.negativeOne (fun p => betaBar G.phase p θ)

/-- The norms of `D_ωχ` and `𝐃_PA` in item 4 for the direction ϑ. -/
def angular (ϑ : planeAt θ) : ℝ≥0∞ :=
  F.rayMax (G.mag θ fun p => two (G.phase.dchi p θ (direction θ ϑ))) +
  F.rayMax (fun p => screenSize G.phase p θ (dA G.phase p θ (direction θ ϑ)))

/-- The hypotheses 1 to 5 on a face. -/
structure Bounds (K h η : ℝ) (prof : Heat.Profiles) : Prop where
  small : h + η ≤ (2*K)⁻¹
  slices : ∀ t, (atTime F.setting t).Bounds K h η
  lapse : ∀ z ∈ ClosedData.cylinder 0 S X, G.slab.n (F.Φ z) ∈ Icc K⁻¹ K
  nullLapse : ∀ z ∈ ClosedData.cylinder 0 S X, G.phase.b (F.Φ z) θ ∈ Icc K⁻¹ K
  ordinary : F.ordinary ≤ ENNReal.ofReal (K*η)
  curvature : F.curvature ≤ ENNReal.ofReal (K*η)
  curvatureTrace : F.curvatureTrace ≤ ENNReal.ofReal (K*η)
  velocity : ∀ ϑ : planeAt θ, ‖ϑ‖ = 1 → F.bulk ⊤ (G.speed ϑ) ≤ ENNReal.ofReal K
  angular : ∀ ϑ : planeAt θ, ‖ϑ‖ = 1 → F.angular ϑ ≤ ENNReal.ofReal (K*η)
  sharp : F.rayQ (G.mag θ fun p => one (G.phase.jet p θ).U) + F.besov slices small prof
    (fun p => one (G.phase.gradP θ (fun q => tau G.phase q θ) p)) ≤ ENNReal.ofReal (K*η)

end Curvature.Optical.MassiveShear.Face
