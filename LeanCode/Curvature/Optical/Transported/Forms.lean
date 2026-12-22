import Curvature.Optical.Transported.Basic
import Curvature.Optical.ClosedData.Metric

/-!
# The null form and screen derivative in transported coordinates

In `st:fm113-1:transported-connection` the screen metric is pulled
back from the slice. The null form is computed independently from the
spacetime Levi-Civita connection. It will have the same value in every
smooth spatial chart.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Transported

open Sharp (X)
open ClosedData
open NormalFoliation (spaceL)
open Chart (Lin Form)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M} {W : Set (ℝ × X)} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d W x u)

def ZIn (ρ : OpenPartialHomeomorph M E) (z : ℝ × X) : Lin X (ℝ × E) :=
  (fderivWithin ℝ (P.ΦIn ρ) (cylinder a c X) z).comp (spaceL X)

def derivativeL (ρ : OpenPartialHomeomorph M E) (z : ℝ × X) : Lin X (ℝ × E) :=
  let p := P.ΦIn ρ z
  (fderivWithin ℝ (d.LIn ρ) (cylinder a c E) p + (d.Γ ρ p).flip (d.LIn ρ p)).comp
    (P.ZIn ρ z)

def formIn (ρ : OpenPartialHomeomorph M E) (z : ℝ × X) : Form X :=
  (d.metricIn ρ (P.ΦIn ρ z)).bilinearComp (P.derivativeL ρ z) (P.ZIn ρ z)

def second (z : ℝ × X) : Form X := P.formIn (chartAt E (x z)) z

def χ : Sharp.Frame.SlabField 0 2 := fun z => Tensor.ofBilinear (P.second z).toBilinForm

def K : Sharp.Frame.SlabField 0 2 := fun z => SectionCurl.K (P.n z) (P.χ z)

def A (z : ℝ × X) : Lin X X := (P.γ z).inverse.comp (P.n z • P.second z)

/-- The connection on pulled back tensors uses the full time interval. -/
def Dt {r q : ℕ} (F : Sharp.Frame.SlabField r q) := SectionCurl.Dt (Icc a c) P.A F

theorem χ_apply (z : ℝ × X) (v w : X) :
    bilinear (P.χ z) v w = P.second z v w :=
  bilinear_ofBilinear _ v w

theorem K_apply (z : ℝ × X) (v w : X) :
    bilinear (P.K z) v w = P.n z * P.second z v w := by
  rw [K,SectionCurl.K_apply,P.χ_apply]

theorem A_apply {z : ℝ × X} (hz : z ∈ P.domain) (v w : X) :
    P.γ z (P.A z v) w = bilinear (P.K z) v w := by
  rw [A,ContinuousLinearMap.comp_apply,(P.γ_invertible hz).self_apply_inverse,K_apply]
  rfl

end Curvature.Optical.Transported
