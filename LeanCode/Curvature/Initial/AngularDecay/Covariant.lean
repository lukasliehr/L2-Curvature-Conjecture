import Curvature.Initial.AngularDecay.Normal

/-!
# Covariant derivatives of the angular fields

The same ambient connection differentiates both the rapidly
decreasing terms and the constant part of a vector. Its array
has zero limit, including after spatial differentiation.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open ForcedStrip (Slot array entries)
open Parabolic.Graph (Data)

private abbrev Triple (r t : ℕ) :=
  (Ambient →L[ℝ] Ambient) × AmbientTensor r t × AmbientTensor r t

private def action {r t : ℕ} (p : Triple r t) : AmbientTensor r t :=
  array (Tensor.covar (Tensor.frameMatrix (RicciCoordinates.basis 3) p.1)
    (entries p.2.1) (entries p.2.2))

private theorem smooth_action (r t : ℕ) : ContDiff ℝ ∞ (action (r := r) (t := t)) := by
  have hc (i j : Fin 3) : ContDiff ℝ ∞ (fun x : Triple r t =>
      Tensor.frameMatrix (RicciCoordinates.basis 3) x.1 i j) := by
    simp only [Tensor.frameMatrix_apply,Module.Basis.dualBasis_apply,RicciCoordinates.basis_repr]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_fst.clm_apply contDiff_const)
  have he (I : ForcedStrip.Slot r t) : ContDiff ℝ ∞ (fun x : Triple r t => x.2.1 I) :=
    (EuclideanSpace.proj (𝕜 := ℝ) I).contDiff.comp contDiff_snd.fst
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [action,array,WithLp.ofLp_toLp,Tensor.covar_apply,entries,Matrix.of_apply]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    contDiff_snd.snd).add
    (ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      (hc _ _).mul (he _))).sub
    (ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      (hc _ _).mul (he _))

private theorem action_zero (r t : ℕ) : action ((0,0,0) : Triple r t) = 0 := by
  ext i
  simp [action,array,Tensor.covar_apply,entries]

namespace ArcChart

variable (B : ArcChart F w d)

variable {B} (hg : Data 1 g k) (hs : S2 F)
include hg hs

theorem Fixed.nScalar {u : Ambient → ℝ} {a : ℝ} (hu : B.Fixed u a) :
    B.Fixed (F.nScalar g w u) 0 := by
  have hh := hu.differential.apply ((B.normal hg hs).fixed hs)
  exact hh.congr (fun _ _ => F.nScalar_eq hg.positive _ _ _) (zero_apply _)

theorem Fixed.vectorD {u X : Ambient → Ambient} {a b : Ambient}
    (hu : B.Fixed u a) (hX : B.Fixed X b) :
    B.Fixed (fun x => F.vectorD g w u x (X x)) 0 := by
  have hh := (hu.differential.apply hX).add ((((B.symbols hg).fixed hs).apply hX).apply hu)
  simp only [zero_apply,add_zero] at hh
  exact hh

theorem Fixed.vectorN {u : Ambient → Ambient} {a : Ambient} (hu : B.Fixed u a) :
    B.Fixed (F.vectorN g w u) 0 :=
  hu.vectorD hg hs ((B.normal hg hs).fixed hs)

theorem Fixed.tensorD {r t : ℕ} {u : Ambient → AmbientTensor r t} {X : Ambient → Ambient}
    {b : Ambient} (hu : B.Fixed u 0) (hX : B.Fixed X b) :
    B.Fixed (fun x => F.tensorD g w u x (X x)) 0 := by
  have hh := (((((B.symbols hg).fixed hs).apply hX).pair
    (hu.pair (hu.differential.apply hX))).post (smooth_action r t))
  simp only [zero_apply,action_zero] at hh
  exact hh

end ArcChart
end Curvature.Initial.AngularDecay
