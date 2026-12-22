import Curvature.Initial.HorizontalCalculus.Basic

/-!
# Differential calculus on a single graph leaf

Item (P3)(vi) in `st:fd062-2:products`. Only the distinguished
direction is used. At the two end leaves the ambient derivatives
are taken within the graph strip.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Ambient → E} (hs : s ∈ times 2) (hv : Smooth F w s V)

theorem mem (F : Phase) (w : Sphere) (hs : s ∈ times 2) (y : Plane) :
    F.X w (s,y) ∈ F.P w s := ⟨F.mem w ⟨hs,trivial⟩,F.u_X w ⟨hs,trivial⟩⟩

theorem smooth_of_global (hv : ContDiff ℝ (∞:ℕ∞ω) V) : Smooth F w s V :=
  fun x _ => ⟨univ,V,isOpen_univ,mem_univ x,hv.contDiffOn,fun _ _ => rfl⟩

include hv in
theorem smooth_within {x : Ambient} (hx : x ∈ F.P w s) :
    ContDiffWithinAt ℝ (∞:ℕ∞ω) V (F.S w) x := by
  obtain ⟨O,A,ho,hm,ha,he⟩ := hv x hx
  refine (ha.contDiffAt (ho.mem_nhds hm)).contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx.1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)] with z hz hz'
  exact (he ⟨hz',hz⟩).symm

include hs hv

theorem pull_smooth : ContDiff ℝ (∞:ℕ∞ω) (fun z => V (F.X w (s,z))) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hh := smooth_within hv (mem F w hs y)
  have hm : MapsTo (fun z => F.X w (s,z)) univ (F.S w) := fun _ _ => F.mem w ⟨hs,trivial⟩
  exact (hh.comp y (F.chart w hs).1.contDiffAt.contDiffWithinAt hm).contDiffAt univ_mem

theorem pull_diff (y v : Plane) :
    fderiv ℝ (fun z => V (F.X w (s,z))) y v =
      fderivWithin ℝ V (F.S w) (F.X w (s,y)) (F.push w s y v) := by
  have hh := ((smooth_within hv (mem F w hs y)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hd := ((F.chart w hs).1.differentiable (by simp) y).hasFDerivAt
  exact DFunLike.congr_fun (hh.comp_hasFDerivAt y hd
    (.of_forall fun _ => F.mem w ⟨hs,trivial⟩)).fderiv v

end Smooth

include h

theorem push_du (y v : Plane) : F.du w (F.X w (s,y)) (F.push w s y v) = 0 := by
  have hh := (h.smooth_u.differentiableOn (by simp) _ (mem F w h.time y).1).hasFDerivWithinAt
  have hd := ((F.chart w h.time).1.differentiable (by simp) y).hasFDerivAt
  have he := hh.comp_hasFDerivAt y hd (.of_forall fun _ => F.mem w ⟨h.time,trivial⟩)
  have hc : (fun x => F.u (x,w)) ∘ (fun z => F.X w (s,z)) = fun _ => s :=
    funext fun _ => (mem F w h.time _).2
  rw [hc] at he
  exact (DFunLike.congr_fun he.fderiv.symm v).trans (by simp)

theorem du_vertical (y : Plane) : F.du w (F.X w (s,y)) w.val ≠ 0 := by
  have hh := (h.smooth_u.differentiableOn (by simp) _ (mem F w h.time y).1).hasFDerivWithinAt
  have ht := F.time_derivative w (z := (s,y)) ⟨h.time,trivial⟩
  have hm : MapsTo (fun t => F.X w (t,y)) (times 2) (F.S w) :=
    fun _ hj => F.mem w ⟨hj,trivial⟩
  have hd := hh.comp_hasDerivWithinAt s ht hm
  have he : HasDerivWithinAt (fun t : ℝ => t) (F.du w (F.X w (s,y)) (F.dt w (s,y) • w.val))
      (times 2) s := hd.congr (fun t ht => (mem F w ht y).2.symm) (mem F w h.time y).2.symm
  have hv := (uniqueDiffOn_Icc (by norm_num : (-2:ℝ) < 2) _ h.time).eq_deriv _
    he ((hasDerivAt_id' s).hasDerivWithinAt)
  rw [map_smul,smul_eq_mul] at hv
  exact right_ne_zero_of_mul (hv.trans_ne one_ne_zero)

theorem push_foot (y : Plane) (V : Ambient) (hv : F.du w (F.X w (s,y)) V = 0) :
    F.push w s y (F.foot w V) = V := by
  let R := V - F.push w s y (F.foot w V)
  have he : F.foot w R = 0 := by
    have hh : F.foot w R = F.foot w V - F.foot w (F.push w s y (F.foot w V)) :=
      map_sub (Parabolic.Graph.horizontal ∘L euclideanOperator (F.Q w)ᵀ) _ _
    rw [hh,F.foot_push w h.time,sub_self]
  have hr : F.du w (F.X w (s,y)) R = 0 := by
    unfold R
    rw [map_sub,hv,push_du h,sub_zero]
  have hh := F.vertical_multiple w R he
  rw [hh,map_smul,smul_eq_mul] at hr
  rw [(mul_eq_zero.mp hr).resolve_right (du_vertical h y),zero_smul] at hh
  exact (sub_eq_zero.mp hh).symm

end Curvature.Initial.HorizontalDerivatives
