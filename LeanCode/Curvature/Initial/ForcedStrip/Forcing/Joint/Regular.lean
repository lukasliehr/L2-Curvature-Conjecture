import Curvature.Initial.ForcedStrip.Forcing.Joint.Caps

/-!
# Regularity of the constraint flux and its divergence

Lemma 49.16 (`st:initial-angular:r-forcing`). Use the Cartesian
connection corrections on the two slots separately. This gives
local extensions of the raised flux and makes it eligible for the
smooth divergence estimates on each leaf.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} (H : Datum τ CL ε g k F) (d : Direction w)

namespace Joint
open VectorTrace (covTwoL regular_prod)
open Continuity (frame)

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "R" => combined F g k w

include H

theorem regular_combined (z : Sphere) : Regular (F.S z) (combined F g k z) := by
  let V := F.S z
  let n := F.N g z
  let A := kArray k
  let C := fun y => Chart.christoffel (field g) y (n y)
  let T := fun y => covTwo (A y)
  let D := fun y => covTwo (fderivWithin ℝ A V y (n y))
  have hk : Regular V A := (JointRegular.fixed (F := F) (FirstNormal.smooth_kArray H)).restrict z
  have hn := (H.inverse.joint_N H.ambient).restrict z
  have hc : Regular V C := ((H.ambient.joint_connection F).restrict z).apply hn
  have ht : Regular V T := hk.post covTwoL.contDiff
  have hd : Regular V D := ((hk.differential (F.unique z)).apply hn).post covTwoL.contDiff
  have hr : Regular V (Chart.ricci (field g)) := (JointRegular.fixed (F := F)
    (contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth_ricci)).restrict z
  let P := fun r : (Chart.Form Ambient × (Ambient →L[ℝ] Ambient)) ×
      (Chart.Form Ambient × Chart.Form Ambient) =>
    r.2.1 - r.1.1.comp r.1.2 - ((r.1.1.flip.comp r.1.2).flip) + r.2.2
  have hp : ContDiff ℝ ∞ P := by
    have hu := contDiff_fst (𝕜 := ℝ) (n := ∞) (E := Chart.Form Ambient)
      (F := Ambient →L[ℝ] Ambient)
    have hl := (Chart.flipOp (E := Ambient) (F := ℝ)).contDiff (n := ∞)
    exact ((contDiff_snd.fst.sub (contDiff_fst.fst.clm_comp contDiff_fst.snd)).sub
      (hl.comp ((hl.comp (hu.comp contDiff_fst)).clm_comp contDiff_fst.snd))).add contDiff_snd.snd
  have he : combined F g k z = fun y => P ((T y,C y),(D y,Chart.ricci (field g) y)) := by
    funext y
    ext u v
    rw [combined,add_apply,add_apply,Phase.tensorN,VectorTrace.covTwo_tensorD]
    rfl
  rw [he]
  exact (regular_prod (regular_prod ht hc) (regular_prod hd hr)).post hp

theorem regular_flux : Regular S (etaFlux F g k w d) := by
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have ht := ((regular_combined H w).post
    (Chart.flipOp (E := Ambient) (F := ℝ)).contDiff).apply (H.inverse.regular_W H.ambient d)
  have hh := ((H.ambient.joint_inverse F).restrict w).apply ht
  have hr := (((H.ambient.joint_form F).restrict w).apply hh).apply hn
  exact (regular_prod hh (regular_prod hr hn)).post
    (φ := fun z => z.1 - z.2.1 • z.2.2) (by fun_prop)

theorem smooth_energy : ContDiff ℝ ∞ (Annulus.E g k) :=
  contDiffOn_univ.mp ((Extension.Classical.Boundary.scalarCurvature_smooth
    (Ω := ⊤) H.ambient.data.metric.contDiffOn (fun z _ => H.ambient.data.positive z)).sub
      (Extension.Classical.Boundary.normKsq_smooth (Ω := ⊤) H.ambient.data.metric.contDiffOn
        H.ambient.data.tensor.contDiffOn (fun z _ => H.ambient.data.positive z)))

theorem derivative_formula (hx : x ∈ S) (u v z : Ambient) :
    combinedDerivative F g k w x u v z =
      fderivWithin ℝ R S x u v z -
      R x (Chart.christoffel (field g) x u v) z -
      R x v (Chart.christoffel (field g) x u z) := by
  let L := (ContinuousLinearMap.apply ℝ ℝ z).comp
    (ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) v)
  have hd := (combined_smooth H w).differentiableOn (by simp) _ hx
  have he := (L.hasFDerivAt.comp_hasFDerivWithinAt x hd.hasFDerivWithinAt).fderivWithin
    (F.unique w x hx)
  change fderivWithin ℝ (L ∘ R) S x u - _ - _ = _
  rw [he]
  rfl

end Joint
end Curvature.Initial.ForcedStrip.Forcing
