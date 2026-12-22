import Curvature.Optical.ClosedData.Projection

/-!
# Signed optical coefficients at the caps

All chart fields in `st:x3-098:closed-optical-data` use the projected
extensions in their section slots. The derivative in a spacetime
direction itself is not projected. In particular k has the minus
sign, the two null second forms have the plus sign, and d is δ − q.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea
open Chart (Form Lin)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) (χ : OpenPartialHomeomorph M E)

local notation "D" => ℝ × E

def secondIn (Y : D → D) (z : D) : Form D :=
  (d.metricIn χ z).bilinearComp ((d.covIn χ Y z).comp (d.projIn χ z)) (d.projIn χ z)

def chiIn := d.secondIn χ (d.LIn χ)

def chiBarIn := d.secondIn χ (d.BIn χ)

def kPIn := -d.secondIn χ (d.TIn χ)

def kappaIn (z : D) : Lin D ℝ :=
  -((d.metricIn χ z) (d.covIn χ (d.TIn χ) z (0,d.VIn χ z))).comp (d.projIn χ z)

def dPIn (f : D → ℝ) (z : D) : Lin D ℝ :=
  (fderivWithin ℝ f (cylinder a c E) z).comp (d.projIn χ z)

def vIn := d.dPIn χ (Real.log ∘ d.ambient.lapseIn χ)

def kappaBarIn := d.kappaIn χ - d.vIn χ

def zetaIn := d.kappaIn χ + d.dPIn χ (Real.log ∘ d.bIn χ)

def zetaBarIn := -d.kappaBarIn χ

def xiIn := d.kappaIn χ + d.vIn χ - d.zetaIn χ

def deltaIn (z : D) := d.kIn χ z (d.VIn χ z) (d.VIn χ z)

def qIn (z : D) :=
  fderivWithin ℝ (Real.log ∘ d.ambient.lapseIn χ) (cylinder a c E) z (0,d.VIn χ z)

def dIn := d.deltaIn χ - d.qIn χ

def nuIn := d.deltaIn χ + d.qIn χ

def accelerationIn (z : D) : E :=
  (d.ambient.spatialIn χ z).inverse ((fderivWithin ℝ
    (Real.log ∘ d.ambient.lapseIn χ) (cylinder a c E) z).comp (spaceL E))

def tauIn (z : D) : ℝ :=
  Chart.traceL ((d.metricIn χ z).inverse.comp (d.chiIn χ z))

def tauBarIn (z : D) : ℝ :=
  Chart.traceL ((d.metricIn χ z).inverse.comp (d.chiBarIn χ z))

theorem chiIn_apply (z u v : D) :
    d.chiIn χ z u v = d.metricIn χ z (d.covIn χ (d.LIn χ) z (d.projIn χ z u))
      (d.projIn χ z v) := rfl

theorem chiBarIn_apply (z u v : D) :
    d.chiBarIn χ z u v = d.metricIn χ z (d.covIn χ (d.BIn χ) z (d.projIn χ z u))
      (d.projIn χ z v) := rfl

theorem kPIn_apply (z u v : D) :
    d.kPIn χ z u v = -d.metricIn χ z (d.covIn χ (d.TIn χ) z (d.projIn χ z u))
      (d.projIn χ z v) := rfl

theorem kappaIn_apply (z v : D) :
    d.kappaIn χ z v = -d.metricIn χ z (d.covIn χ (d.TIn χ) z (0,d.VIn χ z))
      (d.projIn χ z v) := rfl

theorem dIn_apply (z : D) :
    d.dIn χ z = d.kIn χ z (d.VIn χ z) (d.VIn χ z) -
      fderivWithin ℝ (Real.log ∘ d.ambient.lapseIn χ) (cylinder a c E) z (0,d.VIn χ z) := rfl

end Curvature.Optical.ClosedData
