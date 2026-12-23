import Curvature.Aggregation.OrientedGram.JointRows
import Curvature.Optical.HessianProjection.CoefficientRows

/-!
# Joint regularity of functions of two angles

For Lemma `st:fd144-1:compact-adjoint`. A family of two angles on the closed slab is a pair field
if it is smooth in the point at fixed angles and its values and first derivatives are jointly
continuous in the point and in the two angles. Jointly smooth families of one angle and smooth
functions on the slab are pair fields, and so are their sums and their bilinear products. This
applies to `N, N', s, q, h, U, V`, to `τ`, `χ'`, `Ξ'`, `k(N',N')` and to `Z = χ'(U,U)` and `z =
Ξ'(U)`.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.GeometricRows

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.PhaseSlab (joint_continuousOn normal)
open OrientedGram (joint_derivative joint_smooth joint_value point_differentiable)
open Slab (side)

section Calculus

variable {J : Time.Domain} {W W' W'' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W'']

/-- A family of two angles which is smooth in the point of the closed slab, with values and first
derivatives which are jointly continuous in the point and in the angles. -/
structure PairField (J : Time.Domain) (f : Event → Sphere → Sphere → W) : Prop where
  smooth : ∀ θ θ', ContDiffOn ℝ ∞ (fun q => f q θ θ') (side J.carrier Space)
  value : ContinuousOn (fun w : Event × (Sphere × Sphere) => f w.1 w.2.1 w.2.2)
    (side J.carrier Space ×ˢ univ)
  derivative : ContinuousOn (fun w : Event × (Sphere × Sphere) =>
    (diff J (fun q => f q w.2.1 w.2.2) w.1 : ℝ × Space →L[ℝ] W)) (side J.carrier Space ×ˢ univ)

namespace PairField

variable {f f' : Event → Sphere → Sphere → W} {g : Event → Sphere → Sphere → W'}

/-- A smooth function on the slab. -/
theorem outer {f : Event → W} (hf : ContDiffOn ℝ ∞ f (side J.carrier Space)) :
    PairField J fun q _ _ => f q where
  smooth _ _ := hf
  value := hf.continuousOn.comp continuousOn_fst fun _ hw => hw.1
  derivative := (hf.continuousOn_fderivWithin (Buffer.side_unique J) (by simp)).comp
    continuousOn_fst fun _ hw => hw.1

section Single

variable {D : NormalSlab J Space Space} {P : SpherePhase D} {f : Event → Sphere → W}
    (hf : P.JointFunction f)
include hf

/-- A jointly smooth family of the first angle. -/
theorem left : PairField J fun q θ _ => f q θ where
  smooth θ _ := joint_smooth hf θ
  value := (joint_continuousOn hf).comp (continuousOn_fst.prodMk
    (continuous_fst.comp continuous_snd).continuousOn) fun _ hw => ⟨hw.1,mem_univ _⟩
  derivative := (joint_derivative hf).comp (continuousOn_fst.prodMk
    (continuous_fst.comp continuous_snd).continuousOn) fun _ hw => ⟨hw.1,mem_univ _⟩

/-- A jointly smooth family of the second angle. -/
theorem right : PairField J fun q _ θ' => f q θ' where
  smooth _ θ' := joint_smooth hf θ'
  value := (joint_continuousOn hf).comp (continuousOn_fst.prodMk
    (continuous_snd.comp continuous_snd).continuousOn) fun _ hw => ⟨hw.1,mem_univ _⟩
  derivative := (joint_derivative hf).comp (continuousOn_fst.prodMk
    (continuous_snd.comp continuous_snd).continuousOn) fun _ hw => ⟨hw.1,mem_univ _⟩

end Single

variable (hf : PairField J f)
include hf

theorem congr {h : Event → Sphere → Sphere → W}
    (he : ∀ q ∈ side J.carrier Space, ∀ θ θ', h q θ θ' = f q θ θ') : PairField J h where
  smooth θ θ' := (hf.smooth θ θ').congr fun q hq => he q hq θ θ'
  value := hf.value.congr fun w hw => he w.1 hw.1 _ _
  derivative := hf.derivative.congr fun w hw =>
    fderivWithin_congr (fun q hq => he q hq _ _) (he w.1 hw.1 _ _)

/-- The derivative along a jointly continuous vector is jointly continuous. -/
theorem along {A : Set (Event × (Sphere × Sphere))} (hA : A ⊆ side J.carrier Space ×ˢ univ)
    {X : Event × (Sphere × Sphere) → ℝ × Space} (hX : ContinuousOn X A) :
    ContinuousOn (fun w => diff J (fun q => f q w.2.1 w.2.2) w.1 (X w)) A :=
  (hf.derivative.mono hA).clm_apply hX

/-- A continuous linear map. -/
theorem linear (L : W →L[ℝ] W'') : PairField J fun q θ θ' => L (f q θ θ') where
  smooth θ θ' := L.contDiff.comp_contDiffOn (hf.smooth θ θ')
  value := L.continuous.comp_continuousOn hf.value
  derivative := by
    refine ((L.compL ℝ (ℝ × Space) W W'' : _).continuous.comp_continuousOn hf.derivative).congr
      fun w hw => ?_
    exact (L.hasFDerivAt.comp_hasFDerivWithinAt w.1 (point_differentiable hw.1
      (hf.smooth _ _)).hasFDerivWithinAt).fderivWithin (Buffer.side_unique J w.1 hw.1)

omit hf in
/-- The product rule for a bilinear product. -/
theorem rule (L : W →L[ℝ] W' →L[ℝ] W'') (hf : PairField J f) (hg : PairField J g) {q : Event}
    (hq : q ∈ side J.carrier Space) (θ θ' : Sphere) (v : ℝ × Space) :
    diff J (fun q => L (f q θ θ') (g q θ θ')) q v =
      L (f q θ θ') (diff J (fun q => g q θ θ') q v) +
        L (diff J (fun q => f q θ θ') q v) (g q θ θ') := by
  have h₁ := (point_differentiable hq (hf.smooth θ θ')).hasFDerivWithinAt
  have h₂ := (point_differentiable hq (hg.smooth θ θ')).hasFDerivWithinAt
  exact DFunLike.congr_fun (((L.hasFDerivAt.comp_hasFDerivWithinAt q h₁).clm_apply h₂).fderivWithin
    (Buffer.side_unique J q hq)) v

variable (hg : PairField J g)
include hg

/-- A continuous bilinear product. -/
theorem bilinear (L : W →L[ℝ] W' →L[ℝ] W'') :
    PairField J fun q θ θ' => L (f q θ θ') (g q θ θ') where
  smooth θ θ' := (L.contDiff.comp_contDiffOn (hf.smooth θ θ')).clm_apply (hg.smooth θ θ')
  value := (L.continuous.comp_continuousOn hf.value).clm_apply hg.value
  derivative := continuousOn_clm_apply.mpr fun v => by
    refine ContinuousOn.congr ?_ fun w hw => rule L hf hg hw.1 _ _ v
    exact ((L.continuous.comp_continuousOn hf.value).clm_apply
      (hg.derivative.clm_apply continuousOn_const)).add ((L.continuous.comp_continuousOn
        (hf.derivative.clm_apply continuousOn_const)).clm_apply hg.value)

omit hg in
theorem sub (hf' : PairField J f') : PairField J fun q θ θ' => f q θ θ' - f' q θ θ' where
  smooth θ θ' := (hf.smooth θ θ').sub (hf'.smooth θ θ')
  value := hf.value.sub hf'.value
  derivative := (hf.derivative.sub hf'.derivative).congr fun w hw =>
    fderivWithin_fun_sub (Buffer.side_unique J w.1 hw.1) (point_differentiable hw.1 (hf.smooth _ _))
      (point_differentiable hw.1 (hf'.smooth _ _))

end PairField

omit [NormedAddCommGroup W'] [NormedSpace ℝ W'] in
/-- The value of a family of linear maps on a family of vectors. -/
theorem PairField.eval {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {f : Event → Sphere → Sphere → W →L[ℝ] W'} {g : Event → Sphere → Sphere → W}
    (hf : PairField J f) (hg : PairField J g) : PairField J fun q θ θ' => f q θ θ' (g q θ θ') :=
  hf.bilinear hg (.id ℝ (W →L[ℝ] W'))

theorem PairField.smul {c : Event → Sphere → Sphere → ℝ} {g : Event → Sphere → Sphere → W}
    (hc : PairField J c) (hg : PairField J g) : PairField J fun q θ θ' => c q θ θ' • g q θ θ' :=
  hc.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ)

end Calculus

end Curvature.Aggregation.GeometricRows
