import Curvature.Wave.CoordinateMetric
import Curvature.Wave.Background

/-!
# Partial derivatives on coordinate domains

For `st:wave:geometric-setting` and `st:wave:levi-civita`. The time partial
uses the full time interval. Spatial partials use open parameter lines.
The local calculus only needs the part of each line near its base point.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.CoordinateDomain

variable {d : ℕ} (O : CoordinateDomain d) {p : Point d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} {v : E} {i : Fin (d+1)}

theorem open_of_none (h : O.cap = none) : IsOpen O.carrier := by
  have H := O.regular
  rwa [h] at H

theorem slab_of_some {T : ℝ} (h : O.cap = some T) :
    0 < T ∧ RelOpen T O.carrier := by
  have H := O.regular
  rwa [h] at H

theorem uniqueDiff : UniqueDiffOn ℝ O.carrier := by
  cases h : O.cap with
  | none => exact (O.open_of_none h).uniqueDiffOn
  | some T =>
    obtain ⟨ht,W,hw,he⟩ := O.slab_of_some h
    have hs : O.carrier = Mixed.slab 0 T univ W := by
      ext x
      simp [he,Mixed.slab,slab]
    rw [hs]
    exact Mixed.slab_uniqueDiff ht isOpen_univ hw

theorem dense_interior : O.carrier ⊆ closure (interior O.carrier) := by
  cases h : O.cap with
  | none => rw [(O.open_of_none h).interior_eq]; exact subset_closure
  | some T =>
    obtain ⟨ht,W,hw,he⟩ := O.slab_of_some h
    have hs : O.carrier = Mixed.slab 0 T univ W := by
      ext x
      simp [he,Mixed.slab,slab]
    rw [hs]
    exact Mixed.slab_subset_closure_interior ht isOpen_univ hw

def curve (i : Fin (d+1)) (p : Point d) : ℝ → Point d :=
  Fin.cases (fun s => (s,p.2)) (fun j s => (p.1,p.2 + s • EuclideanSpace.single j 1)) i

def origin (i : Fin (d+1)) (p : Point d) : ℝ := Fin.cases p.1 (fun _ => 0) i

def parameters (i : Fin (d+1)) : Set ℝ :=
  Fin.cases (match O.cap with | none => univ | some T => Icc 0 T) (fun _ => univ) i

@[simp] theorem curve_self (i : Fin (d+1)) (p : Point d) :
    curve i p (origin i p) = p := by
  cases i using Fin.cases <;> simp [curve,origin]

theorem curve_has (i : Fin (d+1)) (p : Point d) :
    HasDerivAt (curve i p) (Mixed.slabAxis i) (origin i p) := by
  cases i using Fin.cases with
  | zero => exact (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2)
  | succ j =>
    simpa only [one_smul,curve,origin,Fin.cases_succ,Mixed.slabAxis_succ,Sobolev.axis] using (hasDerivAt_const (0:ℝ) p.1).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const (EuclideanSpace.single j 1)).const_add p.2)

theorem origin_mem (hp : p ∈ O.carrier) (i : Fin (d+1)) :
    origin i p ∈ O.parameters i := by
  cases i using Fin.cases with
  | zero =>
    cases h : O.cap with
    | none => simp [parameters,h]
    | some T =>
      obtain ⟨_,W,_,he⟩ := O.slab_of_some h
      rw [he] at hp
      simpa only [parameters,h,Fin.cases_zero,origin] using (show p.1 ∈ Icc 0 T from hp.1)
  | succ j => exact mem_univ _

theorem origin_unique (hp : p ∈ O.carrier) (i : Fin (d+1)) :
    UniqueDiffWithinAt ℝ (O.parameters i) (origin i p) := by
  apply UniqueDiffOn.uniqueDiffWithinAt _ (O.origin_mem hp i)
  cases i using Fin.cases with
  | zero =>
    cases h : O.cap with
    | none => simp [parameters,h]
    | some T => simpa [parameters,h] using uniqueDiffOn_Icc (O.slab_of_some h).1
  | succ j => exact uniqueDiffOn_univ

theorem curve_eventually (hp : p ∈ O.carrier) (i : Fin (d+1)) :
    ∀ᶠ t in 𝓝[O.parameters i] (origin i p), curve i p t ∈ O.carrier := by
  have hq : Tendsto (curve i p) (𝓝[O.parameters i] (origin i p)) (𝓝 p) := by
    simpa only [ContinuousWithinAt,curve_self] using (curve_has i p).continuousAt.continuousWithinAt (s := O.parameters i)
  cases h : O.cap with
  | none => exact hq.eventually ((O.open_of_none h).eventually_mem hp)
  | some T =>
    obtain ⟨_,W,hw,he⟩ := O.slab_of_some h
    rw [he] at hp ⊢
    filter_upwards [self_mem_nhdsWithin,hq.eventually (hw.eventually_mem hp.2)] with t ht ht'
    refine ⟨?_,ht'⟩
    cases i using Fin.cases with
    | zero => simpa [parameters,h,curve,slab] using ht
    | succ j => exact hp.1

def HasPartial (i : Fin (d+1)) (f : Point d → E) (v : E) (p : Point d) : Prop :=
  HasDerivWithinAt (fun t => f (curve i p t)) v (O.parameters i) (origin i p)

theorem derivative_eq (i : Fin (d+1)) (f : Point d → E) (p : Point d) :
    O.derivative i f p =
      derivWithin (fun t => f (curve i p t)) (O.parameters i) (origin i p) := by
  cases i using Fin.cases with
  | zero =>
    cases h : O.cap with
    | none => simp [O.derivative_open h,curve,origin,parameters,h]
    | some T => rw [O.derivative_zero h]; simp [dt,parameters,curve,origin,h]
  | succ j => simp [dx,parameters,curve,origin]

variable {O}

theorem HasPartial.eq (h : O.HasPartial i f v p) (hp : p ∈ O.carrier) :
    O.derivative i f p = v := by
  rw [derivative_eq]
  exact HasDerivWithinAt.derivWithin h (O.origin_unique hp i)

theorem HasPartial.congr {u : Point d → E} (h : O.HasPartial i f v p)
    (hp : p ∈ O.carrier) (he : EqOn u f O.carrier) : O.HasPartial i u v p :=
  HasDerivWithinAt.congr_of_eventuallyEq_of_mem h
    ((O.curve_eventually hp i).mono fun _ ht => he ht) (O.origin_mem hp i)

theorem has_of_fderivWithin (hp : p ∈ O.carrier) (h : DifferentiableWithinAt ℝ f O.carrier p)
    (i : Fin (d+1)) : O.HasPartial i f (fderivWithin ℝ f O.carrier p (Mixed.slabAxis i)) p := by
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ (O.curve_eventually hp i)
  exact h.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq _ (curve_has i p).hasDerivWithinAt
    (fun _ ht => ht) (curve_self i p).symm

theorem derivative_of_fderivWithin (hp : p ∈ O.carrier)
    (h : DifferentiableWithinAt ℝ f O.carrier p) (i : Fin (d+1)) :
    O.derivative i f p = fderivWithin ℝ f O.carrier p (Mixed.slabAxis i) :=
  (has_of_fderivWithin hp h i).eq hp

theorem HasOrder.has {k : ℕ} (hf : O.HasOrder (k+1) f)
    (hp : p ∈ O.carrier) (i : Fin (d+1)) : O.HasPartial i f (O.derivative i f p) p := by
  unfold HasOrder at hf
  cases h : O.cap <;> rw [h] at hf
  · have hh := has_of_fderivWithin hp (hf.differentiableOn (by simp) _ hp) i
    rwa [hh.eq hp]
  · have hr := hf.1
    cases i using Fin.cases with
    | zero =>
      rw [O.derivative_zero h]
      simpa [HasPartial,curve,parameters,origin,h] using hr.time p hp
    | succ j =>
      simpa [HasPartial,curve,parameters,origin] using hr.space j p hp

theorem HasOrder.cont {k : ℕ} (hf : O.HasOrder (k+1) f) : ContinuousOn f O.carrier := by
  unfold HasOrder at hf
  cases h : O.cap <;> rw [h] at hf
  · exact hf.continuousOn
  · exact hf.1.cont

theorem HasOrder.derivative {k : ℕ} (hf : O.HasOrder (k+1) f) (i : Fin (d+1)) :
    O.HasOrder k (O.derivative i f) := by
  unfold HasOrder at hf ⊢
  cases h : O.cap <;> rw [h] at hf
  · have hc : ContDiffOn ℝ k (fderivWithin ℝ f O.carrier) O.carrier :=
      hf.fderivWithin O.uniqueDiff (by simp)
    exact (hc.clm_apply contDiffOn_const).congr fun x hx =>
      derivative_of_fderivWithin hx (hf.differentiableOn (by simp) _ hx) i
  · cases i using Fin.cases with
    | zero => rw [O.derivative_zero h]; exact hf.2.1
    | succ j => exact hf.2.2 j

theorem HasOrder.cont_derivative {k : ℕ} (hf : O.HasOrder (k+1) f) (i : Fin (d+1)) :
    ContinuousOn (O.derivative i f) O.carrier := by
  cases k with
  | zero =>
    have H := hf.derivative i
    unfold HasOrder at H
    cases h : O.cap <;> rw [h] at H
    · exact H.continuousOn
    · exact H
  | succ k => exact (hf.derivative i).cont

end Curvature.Wave.CoordinateDomain
