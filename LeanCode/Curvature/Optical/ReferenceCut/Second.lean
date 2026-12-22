import Curvature.Geometry.TimeCut.LeafGeometry
import Curvature.Optical.NormalizedPhase.SliceRiemannian
import Curvature.Optical.ReferenceCut.Labels

/-!
# The slice metrics and second forms of a cut

For Lemma `st:fd119-1:reference-cut`. The Koszul formula within the slab gives
`∂_t g = -2nk`, with the one-sided derivative at both caps. The first variation formula for the
normal product of the cut has the same left side, so its second form is k in every label.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalizedPhase.Product

open Angular (Space)
open NormalData (Event)
open Interval ReferenceCut

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "S" => 𝓘(ℝ,Space)

variable {τ m : ℝ} {I : Set ℝ} (P : Product τ m I)

theorem metric_const {p : Event} (hp : p ∈ P.slab) (w u v : Event) :
    fderivWithin ℝ P.metric P.slab p w u v =
      fderivWithin ℝ (fun q => P.metric q u v) P.slab p w := by
  have hd : HasFDerivWithinAt P.metric (fderivWithin ℝ P.metric P.slab p) P.slab p :=
    (P.smooth_metric.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have h := (hd.clm_apply (hasFDerivWithinAt_const u p P.slab)).clm_apply
    (hasFDerivWithinAt_const v p P.slab)
  rw [h.fderivWithin (P.unique p hp)]
  simp

/-- The first variation formula `∂_t g = -2nk`, one-sided at an included cap. -/
theorem h_evolution {p : Event} (hp : p ∈ P.slab) (X Y : Space) :
    HasDerivWithinAt (fun t => P.h (t,p.2) X Y) (-2 * P.n p * P.k p X Y) I p.1 := by
  have hh : DifferentiableWithinAt ℝ (fun q => P.h q X Y) P.slab p :=
    ((P.smooth_h.clm_apply contDiffOn_const).clm_apply contDiffOn_const).differentiableOn
      (by simp) p hp
  have hn := (P.n_pos hp).ne'
  have hc (w u v : Event) : P.metric p (P.Γ p w u) v = 1/2 *
      (fderivWithin ℝ P.metric P.slab p w u v + fderivWithin ℝ P.metric P.slab p u w v -
        fderivWithin ℝ P.metric P.slab p v w u) := by
    change P.metric p ((P.metric p).inverse (Chart.koszul _ w u)) v = _
    rw [(P.metric_invertible hp).self_apply_inverse,Chart.koszul_apply]
  have h0 (w : Event) (c : ℝ) (Z : Space) :
      fderivWithin ℝ P.metric P.slab p w (c,0) (0,Z) = 0 ∧
        fderivWithin ℝ P.metric P.slab p w (0,Z) (c,0) = 0 := by
    constructor <;> rw [P.metric_const hp]
    · rw [show (fun q => P.metric q (c,0) (0,Z)) = fun _ => 0 from
        funext fun q => by rw [metric_apply]; simp,fderivWithin_fun_const]
      rfl
    · rw [show (fun q => P.metric q (0,Z) (c,0)) = fun _ => 0 from
        funext fun q => by rw [metric_apply]; simp,fderivWithin_fun_const]
      rfl
  have ht : fderivWithin ℝ P.metric P.slab p (P.T p) (0,X) (0,Y) =
      (P.n p)⁻¹ * fderivWithin ℝ (fun q => P.h q X Y) P.slab p (1,0) := by
    rw [P.metric_const hp,show (fun q => P.metric q (0,X) (0,Y)) = fun q => P.h q X Y from
      funext fun q => P.slice_pair q X Y,
      show P.T p = (P.n p)⁻¹ • ((1:ℝ),(0:Space)) by simp [T],map_smul,smul_eq_mul]
  have hT : P.metric p (fderivWithin ℝ P.T P.slab p (0,X)) (0,Y) = 0 := by
    have hd := ((P.smooth_n_on.inv fun _ hp => (P.n_pos hp).ne').differentiableOn (by simp) p
      hp).hasFDerivWithinAt.prodMk (hasFDerivWithinAt_const (0:Space) p P.slab)
    rw [show fderivWithin ℝ P.T P.slab p = _ from hd.fderivWithin (P.unique p hp),metric_apply]
    simp
  have hk : P.k p X Y = -(1/2 * ((P.n p)⁻¹ *
      fderivWithin ℝ (fun q => P.h q X Y) P.slab p (1,0))) := by
    have h₁ : fderivWithin ℝ P.metric P.slab p (0,X) (P.T p) (0,Y) = 0 := (h0 _ _ _).1
    have h₂ : fderivWithin ℝ P.metric P.slab p (0,Y) (0,X) (P.T p) = 0 := (h0 _ _ _).2
    rw [k_apply,cov_apply,map_add,add_apply,hT,hc,ht,h₁,h₂]
    ring
  have he : -2 * P.n p * P.k p X Y = fderivWithin ℝ (fun q => P.h q X Y) P.slab p (1,0) := by
    rw [hk]
    field_simp
  exact he ▸ P.time_deriv hh

variable {K : Time.Domain} (hK : K.carrier ⊆ I)
    {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold S ∞ N]
    (e : N ≃ₘ^∞⟮S,S⟯ Space) (a : K) {s : ℝ} (hs : s ∈ K.carrier)

omit [IsManifold S ∞ N] in
include hs in
/-- The induced metric of a slice is the pullback of `g(s)` by the label map. -/
theorem cut_slice : NormalLapse.Product.G A (P.cutField hK) (label e a) s =
    inducedField S S e (fun x : Space => P.h (s,x) : BilinearField S Space) := by
  funext y
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change P.cutField hK (label e a (s,y)) (mfderiv S A (NormalLapse.leaf (label e a) s) y u)
    (mfderiv S A (NormalLapse.leaf (label e a) s) y v) = _
  rw [cutField_apply,leaf_deriv e a hs,leaf_deriv e a hs]
  refine (P.slice_pair (incl (label e a (s,y))) (mfderiv S S e y u) (mfderiv S S e y v)).trans ?_
  rw [label_mem e a hs]
  rfl

include hs in
/-- The second form of the cut is k. -/
theorem cut_second : (P.cut_product hK e a).second s =
    inducedField S S e (fun x : Space => P.k (s,x) : BilinearField S Space) := by
  funext y
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  let Q := P.cut_product hK e a
  have hp : ((s,e y) : Event) ∈ P.slab := ⟨hK hs,mem_univ _⟩
  have h₁ := Q.metric_evolution hs y u v
  have h₂ := (P.h_evolution hp (mfderiv S S e y u) (mfderiv S S e y v)).mono hK
  have he : ∀ r ∈ K.carrier, NormalLapse.Product.G A (P.cutField hK) (label e a) r y u v =
      P.h (r,e y) (mfderiv S S e y u) (mfderiv S S e y v) := fun r hr => by
    rw [P.cut_slice hK e a hr]
    rfl
  have hu := (K.uniqueDiff s hs).eq_deriv _ (h₁.congr_of_mem (fun r hr => (he r hr).symm) hs) h₂
  have hl : NormalLapse.Product.n A (P.cutField hK) (cutClock K) (label e a) s y = P.n (s,e y) := by
    rw [NormalLapse.Product.n,P.cut_lapse hK,label_mem e a hs]
    rfl
  rw [hl] at hu
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (P.n_pos hp).ne') hu

/-- The mean curvature of the cut is the trace of k. -/
theorem cut_trace (y : N) :
    Initial.trace ((P.cut_product hK e a).slice_metric hs) ((P.cut_product hK e a).second s) y =
      Initial.trace (P.slice_riemannian (hK hs)) (fun x : Space => P.k (s,x)) (e y) :=
  Initial.trace_pullback e _ _ (P.cut_slice hK e a hs) (P.cut_second hK e a hs) y

end Curvature.Optical.NormalizedPhase.Product
