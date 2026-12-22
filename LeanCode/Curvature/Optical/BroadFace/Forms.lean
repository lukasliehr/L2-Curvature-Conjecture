import Curvature.Optical.BroadFace.Chart
import Curvature.Optical.ClosedData.Second
import Curvature.Optical.Transported.Projection

/-!
# Section forms on a broad face

For `st:fm096-1:broad-face`, restrict both slots of the spatial second
form to the section. In the mixed component the first input is V.
Each logarithmic correction uses the differential on the section.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.BroadFace.Chart

open ClosedData
open Sharp (X)
open Sharp.Frame (SlabField)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} (H : Chart s Λ E M)

def b (z : ℝ × X) : ℝ := H.d.b (H.Φ z)

def kP : SlabField 0 2 := fun z =>
  Tensor.ofBilinear ((H.d.k (H.Φ z)).compl₁₂ (H.Z z).toLinearMap (H.Z z).toLinearMap)

def kappa : SlabField 0 1 := fun z =>
  (oneFormEquiv X).symm (((H.d.k (H.Φ z)) (H.d.V (H.Φ z)).2).comp (H.Z z).toLinearMap)

def dP (f : ℝ × X → ℝ) : SlabField 0 1 := fun z =>
  (oneFormEquiv X).symm (fderiv ℝ (fun y => f (z.1,y)) z.2).toLinearMap

def v := dP (Real.log ∘ H.n)

def kappaBar := H.kappa - H.v

def zeta := H.kappa + dP (Real.log ∘ H.b)

theorem kP_apply (z : ℝ × X) (v w : X) :
    bilinear (H.kP z) v w = H.d.k (H.Φ z) (H.Z z v) (H.Z z w) :=
  bilinear_ofBilinear _ _ _

theorem kappa_apply (z : ℝ × X) (v : X) :
    oneFormEquiv X (H.kappa z) v = H.d.k (H.Φ z) (H.d.V (H.Φ z)).2 (H.Z z v) := by
  rw [kappa,LinearEquiv.apply_symm_apply]
  rfl

theorem dP_apply (f : ℝ × X → ℝ) (z : ℝ × X) (v : X) :
    oneFormEquiv X (dP f z) v = fderiv ℝ (fun y => f (z.1,y)) z.2 v := by
  rw [dP,LinearEquiv.apply_symm_apply]
  rfl

/-- The metric connection in section coordinates. The projection identity
`Transported.projected_derivativeZ` identifies its matrix with the
projection of the spacetime derivative along the transported chart. -/
def sectionData : SectionCurl.Data s where
  time := H.time
  γ t := (H.P t).g
  smooth := H.γ_smooth.congr (fun z hz => H.P_g hz.1 z.2)
  metric t _ := (H.P t).riemannian
  A := H.A
  connection := H.A_smooth
  compatible := by
    intro t ht x v w
    have hz : (t,x) ∈ H.transport.domain := H.on_face (ClosedData.mem ht)
    rw [H.P_g ht]
    exact (H.transport.compatible hz v w).congr_of_mem (fun _ hr => by rw [H.P_g hr]) ht
  n := H.n
  lapse := H.n_smooth
  positive _ hz := H.transport.n_pos (H.on_face hz)
  χ := H.χ
  smooth_χ := H.χ_smooth
  symmetric _ hz := H.transport.χ_symm (H.on_face hz)

def tau (z : ℝ × X) :=
  SectionCurl.tau (V := X) ((H.P z.1).riemannian.flat z.2) (H.χ z)

theorem tau_eq {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    H.tau (t,x) = H.sectionData.expansion ht x := rfl

end Curvature.Optical.BroadFace.Chart
