import Curvature.Initial.AngularDecay.Motion

/-!
# Differentiating a pullback at fixed physical points

The inverse label differential is used only near infinity, where
it is a smooth perturbation of an invertible linear map. No
lower bound uniform in direction is used or needed.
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

abbrev Room := Ambient × ℝ

def Dx (u : Room → V) (x : Room) :=
  (fderiv ℝ u x).comp (ContinuousLinearMap.inl ℝ Ambient ℝ)

def Dt (u : Room → V) (x : Room) := fderiv ℝ u x (0,1)

def lift (d : Direction w) (A : Sphere → Ambient → V) (x : Room) := A (d.arc x.2) x.1

namespace ArcChart

variable (B : ArcChart F w d)

def path (p : Space) : Room := (B.X p,p.1)
def pull (u : Room → V) := u ∘ B.path
def Smooth (u : Room → V) := ∀ p ∈ B.U, ContDiffAt ℝ ∞ u (B.path p)
def Limit (u : Room → V) (a : ℝ → V) := Fast (B.pull u) a

variable {B} {u : Room → V} {a : ℝ → V}

theorem Smooth.Dt (hu : B.Smooth u) : B.Smooth (Dt u) :=
  fun p hp => ((hu p hp).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffAt_const

theorem Smooth.Dx (hu : B.Smooth u) : B.Smooth (Dx u) :=
  fun p hp => ((hu p hp).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_comp contDiffAt_const

theorem smooth_lift (h : S2 F) (B : ArcChart F w d)
    {A : Sphere → Ambient → V} (hA : JointRegular F A) : B.Smooth (lift d A) := by
  intro p hp
  have hx := B.inside hp
  obtain ⟨O,v,ho,hxO,hv,he⟩ := hA _ _ hx.1
  let L (x : Room) := (x.1,(d.arc x.2).val)
  have hc : ContDiff ℝ ∞ L := contDiff_fst.prodMk (d.arc_smooth.comp contDiff_snd)
  have hc' : Continuous (fun x : Room => (x.1,d.arc x.2)) :=
    continuous_fst.prodMk (d.arc_continuous.comp continuous_snd)
  refine ((hv.contDiffAt (ho.mem_nhds hxO)).comp (f := L) (B.path p) hc.contDiffAt).congr_of_eventuallyEq ?_
  have hi : (B.path p).1 ∈ F.inside (d.arc (B.path p).2) := hx
  filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds
      (show L (B.path p) ∈ O from hxO)),
    (hc'.continuousAt (x := B.path p)).preimage_mem_nhds
      (h.open_interior.mem_nhds (show ((B.path p).1,d.arc (B.path p).2) ∈ F.interiorSet from hi))]
      with y hy hy'
  exact (he _ _ (show (y.1,d.arc y.2) ∈ F.interiorSet from hy').1 hy).symm

theorem deriv_pull (hu : B.Smooth u) {p : Space} (hp : p ∈ B.U) (v : Space) :
    diff v (B.pull u) p = fderiv ℝ u (B.path p) (diff v B.X p,v.1) := by
  have hh := (B.smooth_X.contDiffAt (B.open_set.mem_nhds hp)).differentiableAt (by simp)
  have he := ((hu p hp).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (he.comp p (hh.hasFDerivAt.prodMk hasFDerivAt_fst)).fderiv v

theorem inverse_tail (B : ArcChart F w d) :
    Tail (fun z => ∀ᶠ p in 𝓝 (atZero z), (horizontal B.X p).IsInvertible) := by
  let V := {L : Label →L[ℝ] Ambient | L.inverse ≠ 0}
  have hh : V ∈ 𝓝 (B.M 0) := by
    have hc := (B.M_iso.contDiffAt_map_inverse (n := (1:ℕ∞ω))).continuousAt
    change ContinuousLinearMap.inverse ⁻¹' ({0}ᶜ : Set (Ambient →L[ℝ] Label)) ∈ 𝓝 (B.M 0)
    apply hc.preimage_mem_nhds
    refine isOpen_compl_singleton.mem_nhds ?_
    change (B.M 0).inverse ≠ 0
    intro he
    have he' := B.M_iso.self_apply_inverse (axis 0)
    rw [he,zero_apply,map_zero] at he'
    simpa [axis] using congrArg (fun x : Ambient => x 0) he'
  have hv : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro L hL
    have hi : L.IsInvertible := Classical.byContradiction fun he => hL
      (ContinuousLinearMap.inverse_of_not_isInvertible he)
    exact (hi.contDiffAt_map_inverse (n := (1:ℕ∞ω))).continuousAt.preimage_mem_nhds
      ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hL)
  refine ((B.horizontal_X.base.near hh).and B.horizontal_X.base.smooth).mono fun z hz => ?_
  filter_upwards [hz.2.continuousAt.preimage_mem_nhds (hv.mem_nhds hz.1)] with p hp
  exact Classical.byContradiction fun he => (show (horizontal B.X p).inverse ≠ 0 from hp)
    (ContinuousLinearMap.inverse_of_not_isInvertible he)

theorem Limit.dx (h : B.Limit u a) (hu : B.Smooth u) :
    B.Limit (Dx u) (fun _ => 0) := by
  have hi := B.horizontal_X.map B.M_iso.contDiffAt_map_inverse
  have hl := (Fast.horizontal h).clm_comp hi
  simp only [ContinuousLinearMap.zero_comp] at hl
  refine hl.left ((B.inverse_tail.and (Tail.all (p := fun z => z ∈ interior) fun _ hz => hz)).mono fun z hz => ?_)
  -- Restrict to the chart where the chain rule holds.
  filter_upwards [hz.1,B.open_set.eventually_mem (B.mem hz.2)] with p hp hU
  apply ContinuousLinearMap.ext
  intro v
  have hm := hp.self_apply_inverse v
  change _ = diff (0,(horizontal B.X p).inverse v) (B.pull u) p
  rw [deriv_pull hu hU]
  change diff (0,(horizontal B.X p).inverse v) B.X p = v at hm
  rw [hm]
  rfl

theorem Limit.dt (h : B.Limit u a) (hu : B.Smooth u) :
    B.Limit (Dt u) (deriv a) := by
  have hh := (Fast.turn h).sub (B.turn_X (h.dx hu))
  simp only [sub_zero] at hh
  refine hh.left (Tail.all fun z hz => ?_)
  filter_upwards [B.open_set.eventually_mem (B.mem hz)] with p hp
  change _ = diff (1,0) (B.pull u) p - fderiv ℝ u (B.path p) (turn B.X p,0)
  rw [deriv_pull hu hp,← map_sub]
  simp [turn,pull,Dt]

end ArcChart
end Curvature.Initial.AngularDecay
