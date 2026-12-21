import Curvature.Einstein.CanonicalWave.Gauge
import Curvature.Einstein.CanonicalWave.Normal

/-!
# Canonical wave data and the signed second form

Lemma 27.14 (`st:einstein-a:canonical`). The time index in the
connection is computed by the jet within the time patch. The ordinary
derivative of the normal in each tangent direction vanishes because
the normal equals the constant time vector on the slice.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.CanonicalData
open Sobolev (axis)

/-- Components of the coordinate covariant derivative along the slice. -/
def derivativeNormal (D : Set X) (g : X → Sym 4) (x : SpatialVector) (i : Fin 3)
    (μ : Fin 4) : ℝ :=
  let y := point 0 x
  fderiv ℝ (fun u => normal (g (point 0 u)) μ) x (axis i) +
    ∑ ν, christoffel (g y) (jetWithin D g y) μ i.succ ν * normal (g y) ν

/-- The spatial second form with the future normal and the negative sign. -/
def secondForm (D : Set X) (g : X → Sym 4) (x : SpatialVector) : Mat 3 :=
  Matrix.of fun i j =>
    -pairing (g (point 0 x)) (WithLp.toLp 2 (derivativeNormal D g x i)) (axis j.succ)

theorem secondForm_apply (D : Set X) (g : X → Sym 4) (x : SpatialVector) (i j : Fin 3) :
    secondForm D g x i j =
      -(∑ μ, (g (point 0 x)).val j.succ μ * derivativeNormal D g x i μ) := by
  change -(derivativeNormal D g x i ⬝ᵥ (g (point 0 x)).val *ᵥ Pi.single j.succ 1) = _
  rw [mulVec_single_one,dotProduct]
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun μ _ => by
    change derivativeNormal D g x i μ * (g (point 0 x)).val μ j.succ = _
    rw [(symm _).apply j.succ μ,mul_comm]

namespace Patch

variable {J : Time.Domain} {U : Set SpatialVector} {x : SpatialVector}
    {h k : Field} {g : X → Sym 4} (p : Patch U h k) (h₀ : (0:ℝ) ∈ J.carrier)
    (hg : ContDiffOn ℝ 1 g (patch J U)) (hd : HasData (patch J U) g (g₀ h) (g₁ h k))

include p h₀ hd

theorem derivativeNormal_initial (hx : x ∈ U) (i : Fin 3) (μ : Fin 4) :
    derivativeNormal (patch J U) g x i μ =
      christoffel (g (point 0 x)) (jetWithin (patch J U) g (point 0 x)) μ i.succ 0 := by
  rw [derivativeNormal,p.normal_derivative h₀ hd hx,p.normal_initial h₀ hd hx]
  simp [Pi.single_apply]

include hg

theorem secondForm_initial (hx : x ∈ U) : secondForm (patch J U) g x = k x := by
  have hr : g (point 0 x) ∈ regular := by
    rw [(hd _ (mem_patch.mpr ⟨h₀,hx⟩)).1]
    exact admissible_regular (p.g₀_admissible hx)
  ext i j
  rw [secondForm_apply]
  simp only [p.derivativeNormal_initial h₀ hd hx]
  rw [christoffel_lower hr,p.initial_space h₀ hg hd hx i,p.initial_space h₀ hg hd hx j,
    (p.initial h₀ hd hx).2.2]
  simp only [block_succ,block_zero,prepend_zero,prepend_succ,Pi.zero_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

theorem canonical_initial (hx : x ∈ U) :
    (∀ ν, gauge (g (point 0 x)) (jetWithin (patch J U) g (point 0 x)) ν = 0) ∧
    normal (g (point 0 x)) = Pi.single 0 1 ∧
    pairing (g (point 0 x)) (axis 0) (axis 0) = -1 ∧
    (∀ i : Fin 3, pairing (g (point 0 x)) (axis 0) (axis i.succ) = 0) ∧
    (∀ v w : SpatialVector, pairing (g (point 0 x)) (point 0 v) (point 0 w) =
      v.ofLp ⬝ᵥ h x *ᵥ w.ofLp) ∧ secondForm (patch J U) g x = k x :=
  ⟨p.gauge_zero h₀ hg hd hx,p.normal_initial h₀ hd hx,(p.reference h₀ hd hx).1,
    (p.reference h₀ hd hx).2,p.induced h₀ hd hx,p.secondForm_initial h₀ hg hd hx⟩

end Patch
end Curvature.Einstein.CanonicalData
