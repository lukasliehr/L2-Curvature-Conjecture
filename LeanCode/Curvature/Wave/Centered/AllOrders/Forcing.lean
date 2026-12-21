import Curvature.Wave.Centered.AllOrders.Reflection

/-!
# Compatible forcing and the central Cauchy value

For `st:fd029-3:linear-step`, compare continuous representatives of
the force using their common physical L² class on each slice. The
middle value recovered by cone uniqueness is then the prescribed
initial datum at every Sobolev order.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Centered
open Sobolev

variable {d q : ℕ} {S : System d q} {T lam Λ s : ℝ} {u₀ : Data d q} {f : Tower d q}

def backwardForce (f : Tower d q) : Tower d q := fun m t => -f m (-t)
def shiftForce (T : ℝ) (f : Tower d q) : Tower d q := fun m t => f m (t-T)

theorem negative_time (hs : s ∈ Icc 0 T) : -s ∈ Icc (-T) T :=
  ⟨neg_le_neg hs.2,(neg_nonpos.mpr hs.1).trans (hs.1.trans hs.2)⟩

theorem backwardForce_smooth (hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Icc (-T) T)) (m : ℕ) :
    ContDiffOn ℝ ∞ (backwardForce f m) (Icc 0 T) :=
  ((hf m).comp contDiffOn_id.neg (fun _ hs => negative_time hs)).neg

theorem backwardForce_compatible (hf : ∀ t ∈ Icc (-T) T, Compatible (fun m => f m t))
    (hs : s ∈ Icc 0 T) : Compatible (fun m => backwardForce f m s) := by
  intro m
  unfold backwardForce
  rw [map_neg]
  exact congrArg Neg.neg (hf (-s) (negative_time hs) m)

theorem shiftForce_smooth (hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Icc (-T) T)) (m : ℕ) :
    ContDiffOn ℝ ∞ (shiftForce T f m) (Icc 0 (2*T)) :=
  (hf m).comp (contDiffOn_id.sub contDiffOn_const) (fun _ hs => shift_time hs)

theorem shiftForce_compatible (hf : ∀ t ∈ Icc (-T) T, Compatible (fun m => f m t))
    (hs : s ∈ Icc 0 (2*T)) : Compatible (fun m => shiftForce T f m s) :=
  hf (s-T) (shift_time hs)

variable {hfor : (S.shift T).Bounded (2*T) lam Λ} {hback : S.backward.Bounded T lam Λ}
    (b : Evolution hback u₀ (backwardForce f))
    (e : Evolution hfor (fun m => b.u m T) (shiftForce T f))

theorem force_pair (hs : s ∈ Icc 0 T) (x : Eucl d) :
    e.force (s,x) = -b.force (T-s,x) := by
  have hs' : s ∈ Icc 0 (2*T) := ⟨hs.1,by linarith [hs.1,hs.2]⟩
  have ht := reflected_time hs
  have hh : (fun y => e.force (s,y)) =ᵐ[volume] (fun y => -b.force (T-s,y)) := by
    have hc := b.source _ ht
    rw [backwardForce,neg_sub,map_neg] at hc
    filter_upwards [e.source _ hs',hc,Lp.coeFn_neg (physical 0 (f 0 (s-T)))] with y hy hb hn
    rw [hy,hb,hn,Pi.neg_apply,neg_neg]
    rfl
  exact congrFun ((Continuous.ae_eq_iff_eq volume
    (slab_slice_continuous e.source_smooth.continuousOn hs')
    (slab_slice_continuous b.source_smooth.continuousOn ht).neg).mp hh) x

theorem initial_pair (x : Eucl d) : e.solution (0,x) = b.solution (T,x) := by
  have ht := right_mem_Icc.mpr hback.time.le
  exact congrFun (e.initial_value (fun y => b.solution (T,y))
    (slab_slice_continuous b.joint.continuousOn ht) (b.represents _ ht)) x

theorem middle_pair (hshort : (S.shift T).Bounded T lam Λ) (x : Eucl d) :
    e.solution (T,x) = b.solution (0,x) :=
  middle_force hshort e.joint e.pointwise e.source_smooth.continuousOn b.joint b.pointwise
    (fun _ hs => force_pair b e hs) (initial_pair b e) x

theorem middle_all (hshort : (S.shift T).Bounded T lam Λ) (h₀ : Compatible u₀) (m : ℕ) :
    e.u m T = u₀ m := by
  have ht : T ∈ Icc 0 (2*T) := ⟨hshort.time.le,by linarith [hshort.time]⟩
  have hmid : physical 0 (e.u 0 T) = physical 0 (u₀ 0) := by
    have hb := b.represents 0 (left_mem_Icc.mpr hshort.time.le)
    rw [b.initial] at hb
    apply Lp.ext
    exact (e.represents T ht).symm.trans ((EventuallyEq.of_eq (funext (middle_pair b e hshort))).trans hb)
  apply Hs.realPhysical_injective (Nat.cast_nonneg m)
  exact ((e.compatible T ht).physical_eq m).trans (hmid.trans (h₀.physical_eq m).symm)

end Curvature.Wave.Centered
