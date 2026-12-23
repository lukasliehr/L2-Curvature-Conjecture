import Curvature.Optical.MassiveShear.Residual.Statement
import Curvature.Optical.MassiveShear.Transverse

/-!
# The residual pair lies in the domain of the block

For `st:fd116-2:angular-gradient`. On every cut the trace-free shear is a smooth square integrable
section with square integrable gradient, by the exterior decay of the shear. So `(χ̂,0)` belongs to
the domain of the closure of `D`. The residual pair `R = (Y,iZ)` is the difference of `(χ̂,0)` and
the components of the split.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open AngularGeometry.PositivePhase
open Heat.Parameter (Time)
open PhaseSlab (chiHat)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

section Shear

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The trace-free shear is square integrable on every cut together with its gradient. -/
theorem Prepared.shearValue_square :
    (D.sheet v θ t).Square fun p => AngularGeometry.two (chiHat D.phase p θ) := by
  obtain ⟨P,hθ,hK⟩ := Patch.exists θ
  have h₁ : P.ang (P.ψ θ) = θ := P.ψ.left_inv hθ
  have hk : P.ψ θ ∈ interior P.K := mem_interior_iff_mem_nhds.mpr hK
  have hs := Geometry.Exterior.shearA P D.exterior D.coordinates
  have h₂ := Prepared.Tame.square v (t := t) (hs.tame le_rfl) hk
    (screen_tensor (chiHat_screen D.phase) (mem_univ (P.ang (P.ψ θ))))
    fun y => Geometry.shearA_eq P (z := (t.val,y,P.ψ θ)) t.property
  rwa [h₁] at h₂

/-- The trace-free shear is a symmetric trace-free tensor at the points of a cut. -/
theorem Prepared.shearValue_stf (y : X) : (D.phase.jet ((D.sheet v θ t).Φ y) θ).stf
    (AngularGeometry.two (chiHat D.phase ((D.sheet v θ t).Φ y) θ)) =
      AngularGeometry.two (chiHat D.phase ((D.sheet v θ t).Φ y) θ) := by
  have hp : ((D.sheet v θ t).Φ y).1 ∈ Icc 0 S := (D.sheet v θ t).time
  have h₁ := chiHat_stf D.phase hp (mem_univ θ)
  have h₂ := (D.sheet v θ t).stf_stf y (chi_screen D.phase)
  exact (congrArg _ h₁).trans (h₂.trans h₁.symm)

/-- The pair `(χ̂,0)` belongs to the domain of the block. -/
theorem Prepared.shearValue_domain : D.InDomain v θ t ((D.sheet v θ t).skew
    (fun p => AngularGeometry.two (chiHat D.phase p θ)) fun _ => 0) :=
  D.inDomain_skew (D.shearValue_square v θ t) (Sheet.Square.zero _) (D.shearValue_stf v θ t)

end Shear

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ}

/-- The residual pair `R = (Y,iZ)` belongs to the domain of the closure of `D` on every cut. -/
theorem Prepared.Split.residualPair_domain (H : D.Split U Z) (v : ℝ) (θ : Sphere) (t : Time S) :
    D.InDomain v θ t (D.residualPair U Z v θ t) := by
  have he : D.residualPair U Z v θ t =
      (D.sheet v θ t).skew (fun p => AngularGeometry.two (chiHat D.phase p θ)) (fun _ => 0) -
        fun y => D.components v θ U Z (t.val,y) := by
    funext y
    rw [Pi.sub_apply,H.components_eq v θ t y]
    have h₁ := H.at_value t ((D.sheet v θ t).κ y) θ
    refine Eq.trans ?_ ((D.sheet v θ t).skewPair_sub y _ _ _ _)
    exact congrArg₂ (fun a b => (D.sheet v θ t).skewPair a b y)
      (congrArg (AngularGeometry.two (chiHat D.phase ((D.sheet v θ t).Φ y) θ) - ·) h₁.1.symm)
      ((congrArg Neg.neg h₁.2.symm).trans (zero_sub _).symm)
  rw [he]
  exact (D.shearValue_domain v θ t).sub (H.components_domain v θ t)

end Curvature.Optical.MassiveShear
