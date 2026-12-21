import Curvature.Registration.Prefix.JetFlux.Connection
import Curvature.Registration.Prefix.JetEnergy.Slices
import Curvature.Registration.Prefix.Trace.Components

/-!
# Both factors on the same closed section

Apply the global optical trace to the connection on the moving
ball. The full curvature jet uses the earlier graph in its slice
estimate. No essential supremum in time replaces an endpoint.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.JetFlux
open ScalarRegion (projection)

open SpatialCap.Region (sliceForm form_smooth size_slice)
open ScalarRegion.Sections (constant section_norm)
open Extension.Classical (Choices Setup)
open Angular (Sphere)
open Harmonic (X)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Family.Base W F A)

variable (C : I.Configuration) (i : Fin 2) (θ : Sphere) (v : ℝ)

theorem connection_section (t : ℝ) (ht : t ∈ I.cut.J) :
    let H := C.faces i θ v
    eLpNorm (fun x => I.labelLength I.cap.R.C.A (t,x)) 4
      ((H.area t).restrict (H.cutSection C.setting.region t)) ≤
        coefficientFactor F * ENNReal.ofReal (M * η) := by
  intro H
  let T := I.refTime ⟨t,ht⟩
  let R := I.cap.R
  let G := sliceForm I.coord t
  let V := R.leafArray T R.C.A
  let r := F.radius W.d t
  have hh : t ∈ SpatialCap.times := I.time_sub ht
  have hg (x : X) (v w : X) : G x v w = G x w v :=
    I.coord.symm (z := (t,x)) ⟨hh,trivial⟩ _ _
  have hc (x : X) : SpatialCap.Comparable F.Λ (G x) :=
    I.coord.comparison (t,x) ⟨hh,trivial⟩
  have hC := (form_smooth I.coord hh).continuous
  have hV : ContDiff ℝ ∞ V := R.leafArray_smooth T _ R.C.smooth_A
  have hR : (F.R₁+F.Rin)/2 ≤ r ∧ r ≤ F.R₁ := I.G.radius_bounds ht
  have h₀ := half_pos (add_pos F.R₁_pos F.pos)
  have he := section_norm (G := G) (H.y t) h₀ F.one_le hR.1 isOpen_univ (subset_univ _)
    hV.contDiffOn hg hc hC (H.comparison t hh) H.v
  have ha : H.cutSection C.setting.region t ⊆ closedBall (0:X) r :=
    fun _ hx => (C.setting.region.cut_iff.mp hx.2).2.1
  have hb : (fun x => I.labelLength R.C.A (t,x)) = fun x => ‖V x‖ :=
    funext fun _ => (R.leafArray_norm T R.C.A _).symm
  rw [hb,eLpNorm_norm,H.area_eq]
  refine ((eLpNorm_mono_measure _ (Measure.restrict_mono ha le_rfl)).trans he).trans ?_
  rw [coefficientFactor,mul_assoc,mul_assoc]
  exact mul_le_mul_right ((size_slice I.coord hh measurableSet_ball V).trans
    (mul_le_mul_right (leaf_size I T (hR.2.trans F.R₁_lt.le)) _)) _

theorem on_connection (hs : 2*M*η ≤ 1/2) :
    OnSections C.setting.region (C.faces i θ v) (I.labelLength I.cap.R.C.A)
      (coefficientFactor F) := by
  intro t ht
  exact (connection_section I C i θ v t ht).trans (mul_le_of_le_one_right zero_le
    (ENNReal.ofReal_le_one.mpr (by linarith)))

end Curvature.Registration.Prefix.JetFlux
