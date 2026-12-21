import Curvature.Initial.ForcedStrip.Forcing.Joint.Metric
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Bridge

/-!
# The projected flux of the combined constraint tensor

In `st:initial-angular:r-forcing` the leaf one-form has second
argument W and its first argument is tangent. Raise the ambient
covector and project before taking the tangential divergence.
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

def eta (F : Phase) (g k : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  (combined F g k w x).flip (F.W w g d x)

def etaFlux (F : Phase) (g k : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  F.projection g w x ((form (g x)).inverse (eta F g k w d x))

namespace Joint
open LocalLevels (Data normal normalAction level)
open Continuity (frame invRoot)

variable (hx : x ∈ F.inside w)
    (G : Levels.Extension F g w (F.inside w) (fun y => F.u (y,w)))

local notation "I" => 𝓘(ℝ,Ambient)
local notation "M" => Local.ambient g
local notation "K" => Local.ambient k
local notation "φ" => (fun y => F.u (y,w))
local notation "O" => F.inside w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "R" => combined F g k w
local notation "b₀" => finBasis ℝ Ambient

local notation "E₀" => etaFlux F g k w d

def lift (V : Ambient → Ambient) : TangentField Ambient Ambient := fun y => V y

theorem smooth_lift {A : Ambient → Ambient} (hA : ContDiffOn ℝ ∞ A (F.S w)) :
    SmoothOn (lift A) O :=
  contMDiffOn_vectorSpace_iff_contDiffOn.mpr (hA.mono fun _ hy => hy.1)

include H

theorem smooth_W : SmoothOn (lift W) O :=
  smooth_lift (H.inverse.regular_W H.ambient d).smooth

theorem smooth_flux : ContDiffOn ℝ ∞ E₀ (F.S w) := by
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth
  have ht := ((Chart.flipOp (E := Ambient) (F := ℝ)).contDiff.comp_contDiffOn
    (combined_smooth H w)).clm_apply (H.inverse.regular_W H.ambient d).smooth
  have hh := ((H.ambient.joint_inverse F).restrict w).smooth.clm_apply ht
  have hg := ((H.ambient.joint_form F).restrict w).smooth
  exact hh.sub (((hg.clm_apply hh).clm_apply hn).smul hn)

theorem flux_tangent (hy : x ∈ F.S w) : F.du w x (E₀ x) = 0 :=
  F.projected_tangent w H.ambient.data.positive H.inverse hy _

theorem flux_pair (hy : x ∈ F.S w) (v : Ambient) (hv : F.du w x v = 0) :
    form (g x) (E₀ x) v = R x v (W x) := by
  have hp := H.ambient.data.positive
  rw [etaFlux,F.projection_adjoint hp,F.projection_fixed w hp H.inverse hy v hv,
    (RicciCoordinates.form_invertible (hp x).det_pos.ne').self_apply_inverse]
  rfl

theorem projected_tangent (y) (hy : y ∈ O) :
    mvfderiv I φ y (lift E₀ y) = 0 := by
  rw [Levels.model_du,← fderivWithin_of_mem_nhds (F.strip_mem w hy)]
  exact flux_tangent H d hy.1

include G

theorem included_pair (s : ℝ) (z : level O φ s) :
    letI := (G.data.embedded s).charted
    ∀ v, M z.val (E₀ z.val) (G.data.incl s z v) =
      G.data.eta K s (lift W) z v := by
  letI := (G.data.embedded s).charted
  intro v
  have hz := z.property.1
  have ht := (G.data.tangent_iff s z _).mp ⟨v,rfl⟩
  rw [Levels.model_du,← fderivWithin_of_mem_nhds (F.strip_mem w hz)] at ht
  refine (flux_pair H d hz.1 _ ht).trans ?_
  exact (combined_eq H hz G _ _).symm

theorem intrinsic_flux (s : ℝ) (z : level O φ s) :
    letI := (G.data.embedded s).charted
    G.data.divForm s (G.data.eta K s (lift W)) z =
      F.divP g w E₀ z.val := by
  letI := (G.data.embedded s).charted
  letI := (G.data.embedded s).manifold
  let T := G.data.sourceTensor K
  let A := G.data.testOneForm T s (lift W)
  let r := G.data.riemannian s
  let Y : TangentField LocalLevels.Plane (level O φ s) :=
    fun q => (r.flat q).symm (G.data.eta K s (lift W) q)
  have hs : SmoothOn Y univ := by
    let B := (r.toSmoothMetric.lowerSlot (0 : Fin 1) (0 : Fin 1)).symm A
    have hr : Tensor.RegularOn (finBasis ℝ LocalLevels.Plane) ∞ B univ :=
      r.toSmoothMetric.smooth_raiseSlot _ 0 0
        (G.data.testOneForm_smooth T s (lift W) (G.data.sourceTensor_smooth K
          (H.level_tensor O).1) (smooth_W H d))
    have he : Tensor.vectorFieldEquiv LocalLevels.Plane (level O φ s) B = Y := by
      funext y
      letI := tangent_finite 𝓘(ℝ,LocalLevels.Plane) y
      exact (LocalLevels.Reduction.raise_oneForm (r.flat y) (A y)).trans
        (congrArg (r.flat y).symm (G.data.source_testOneForm s (lift W) K y))
    rw [← he]
    exact Tensor.smooth_vectorFieldEquiv _ isOpen_univ hr
  have hi (y : level O φ s) : G.data.incl s y (Y y) = lift E₀ y.val := by
    obtain ⟨v,hv⟩ := (G.data.tangent_iff s y _).mpr (projected_tangent H d y.val y.property.1)
    suffices Y y = v by rw [this,hv]
    apply r.nondegenerate y
    ext t
    change G.data.gamma s y ((r.flat y).symm (G.data.eta K s (lift W) y)) t =
      M y.val (G.data.incl s y v) (G.data.incl s y t)
    rw [hv]
    exact (r.sharp_apply _ _).trans (included_pair H d G s y t).symm
  have hh := smooth_lift (smooth_flux H d)
  have hv := G.data.adjusted_divergence s z hh (projected_tangent H d) Y
    (hs.contMDiffAt univ_mem) (.of_forall hi)
  exact hv.symm.trans (Bridge.adjusted_eq H z.property.1 G hh
    (projected_tangent H d) (fun _ _ => rfl))

end Joint
end Curvature.Initial.ForcedStrip.Forcing
