import Curvature.Initial.AngularIncrement.Mixed

/-!
# Angular increments of smooth spatial fields

Lemma 62.5 (`st:fm084-1:angular-increment`). The underlying real
normed-space statement applies both to real and to complex inner
product spaces. The spatial derivative has the Cartesian square-sum
norm, with the angular direction held fixed in every component.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial
open Angular (Sphere Space planeAt identifyPlane tangentIncl roundAngle sphereVelocity)
open Coercivity (radial radial_smooth radial_unit)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace AngularIncrement
open AngularChain (d)
open Sobolev (Gradient classicalGradient axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Space × Sphere → E} {M : ℝ}

variable (hv : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) ∞ v)

include hv

theorem angular_intrinsic (w : Sphere) (e : TangentSpace (𝓡 2) w) (x : Space) :
    angular v w (identifyPlane w e) x =
      mfderiv (𝓡 2) 𝓘(ℝ,E) (fun z => v (x,z)) w e :=
  RoundCaps.differential_eq
    ((hv.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).comp (contMDiff_const.prodMk contMDiff_id)) w e

theorem intrinsic_bound :
    Bound v M ↔
      ∀ (w : Sphere) (e : TangentSpace (𝓡 2) w), ‖tangentIncl w e‖ = 1 →
        eLpNorm (fun x => (mfderiv (𝓡 2) 𝓘(ℝ,E) (fun z => v (x,z)) w e : E)) 2 volume ≤
          ENNReal.ofReal M := by
  constructor
  · intro hb w e he
    simp_rw [← angular_intrinsic hv]
    exact hb w (identifyPlane w e) he
  · intro hb w e he
    obtain ⟨a,rfl⟩ := (identifyPlane w).surjective e
    rw [funext (angular_intrinsic hv w a)]
    exact hb w a he

theorem gradient_bound :
    Bound (spatial v) M ↔
      ∀ (w : Sphere) (e : planeAt w), ‖e‖ = 1 →
        eLpNorm (classicalGradient (angular v w e)) 2 volume ≤ ENNReal.ofReal M := by
  have he (w : Sphere) (e : planeAt w) :
      angular (spatial v) w e = classicalGradient (angular v w e) :=
    funext (gradient_angular hv w e)
  simp only [Bound,he]

variable [FiniteDimensional ℝ E]

theorem intrinsic_increment (hM : 0 ≤ M)
    (hb : ∀ (w : Sphere) (e : TangentSpace (𝓡 2) w), ‖tangentIncl w e‖ = 1 →
      eLpNorm (fun x => (mfderiv (𝓡 2) 𝓘(ℝ,E) (fun z => v (x,z)) w e : E)) 2 volume ≤
        ENNReal.ofReal M) (ν w : Sphere) :
    eLpNorm (fun x => v (x,w) - v (x,ν)) 2 volume ≤
      ENNReal.ofReal (π/2 * M * ‖w.val - ν.val‖) :=
  increment hv hM ((intrinsic_bound hv).mpr hb) ν w

theorem gradient_increment (hM : 0 ≤ M)
    (hb : ∀ (w : Sphere) (e : planeAt w), ‖e‖ = 1 →
      eLpNorm (classicalGradient (angular v w e)) 2 volume ≤ ENNReal.ofReal M)
    (ν w : Sphere) :
    eLpNorm (fun x => classicalGradient (fun y => v (y,w)) x -
        classicalGradient (fun y => v (y,ν)) x) 2 volume ≤
      ENNReal.ofReal (π/2 * M * ‖w.val - ν.val‖) :=
  increment (spatial_smooth hv) hM ((gradient_bound hv).mpr hb) ν w

end AngularIncrement
end Curvature.Initial
