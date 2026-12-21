import Curvature.Einstein.ConeUniqueness.State

/-!
# Within-derivatives of the reflected state

In `st:a3-end-wave:cones`, reflecting time only multiplies the time
derivative by the chosen sign. The spatial lines stay in the same time
slice. Restricting to the cone gives all regularity required by the
finite propagation theorem, through the terminal time.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cone
open Wave (Eucl Point)
open Sobolev (axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem regular_relative {D : Set (Point 3)} {T : ℝ} {u : Point 3 → E}
    (hT : 0 < T) (hD : Wave.RelOpen T D) (hu : ContDiffOn ℝ ∞ u D) :
    Wave.Regular T D u := by
  refine ⟨hu.continuousOn,?_,?_,(Frozen.partialD_smooth hT hD hu 0).continuousOn,
    fun j => (Frozen.partialD_smooth hT hD hu j.succ).continuousOn⟩
  · intro p hp
    have hc : D ∈ 𝓝[Wave.slab T] p := by
      obtain ⟨W,ho,rfl⟩ := hD
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hp.2))
    have ht := ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
      (s := Icc 0 T)
    have hd := (hu.differentiableOn (by simp) _ hp).hasFDerivWithinAt.mono_of_mem_nhdsWithin hc
    exact (hd.comp_hasDerivWithinAt p.1 ht (fun _ hs => hs)).differentiableWithinAt.hasDerivWithinAt
  · intro j p hp
    have hs : HasDerivAt (fun r : ℝ => (p.1,p.2 + r • axis j)) (0,axis j) 0 :=
      (hasDerivAt_const 0 p.1).prodMk
        (by simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add p.2))
    have hd := (hu.differentiableOn (by simp) _ hp).hasFDerivWithinAt
    exact (hd.comp_hasDerivAt_of_eq 0 hs (hD.eventually_space hp j)
      (by simp)).differentiableAt.hasDerivAt

namespace Data
variable (K : Data) {D : Set X} {u : X → E} {p : Point 3}

theorem maps (hs : K.closed ⊆ D) : MapsTo K.reflect K.forward D :=
  fun _ hp => hs (K.reflect_maps (K.forward_subset hp))

theorem reflected_regular (hT : 0 < K.height) (hs : K.closed ⊆ D) (hu : ContDiffOn ℝ ∞ u D) :
    Wave.Regular K.height K.forward (u ∘ K.reflect) :=
  regular_relative hT K.relative_open (hu.comp K.reflect.contDiff.contDiffOn (K.maps hs))

theorem derivative (hT : 0 < K.height) (hs : K.closed ⊆ D) (hu : ContDiffOn ℝ ∞ u D)
    (hp : p ∈ K.forward) :
    fderivWithin ℝ (u ∘ K.reflect) K.forward p =
      (fderivWithin ℝ u D (K.reflect p)).comp K.reflect :=
  (((hu.differentiableOn (by simp) _ (K.maps hs hp)).hasFDerivWithinAt.comp p
    K.reflect.hasFDerivAt.hasFDerivWithinAt (K.maps hs))).fderivWithin
    (Frozen.uniqueDiff hT K.relative_open _ hp)

theorem time_derivative (hT : 0 < K.height) (hs : K.closed ⊆ D) (hu : ContDiffOn ℝ ∞ u D)
    (hp : p ∈ K.forward) :
    Wave.dt K.height (u ∘ K.reflect) p = K.sign • dₐ D u 0 (K.reflect p) := by
  have hh := Frozen.partialD_eq hT K.relative_open
    (hu.comp K.reflect.contDiff.contDiffOn (K.maps hs)) 0 hp
  rw [Frozen.partialD_zero,K.derivative hT hs hu hp,ContinuousLinearMap.comp_apply] at hh
  refine hh.trans ?_
  change fderivWithin ℝ u D (K.reflect p) (K.reflect (1,0)) = _
  rw [K.reflect_time,map_smul]
  rfl

theorem space_derivative (hT : 0 < K.height) (hs : K.closed ⊆ D) (hu : ContDiffOn ℝ ∞ u D)
    (j : Fin 3) (hp : p ∈ K.forward) :
    Wave.dx (u ∘ K.reflect) j p = dₐ D u j.succ (K.reflect p) := by
  have hh := Frozen.partialD_eq hT K.relative_open
    (hu.comp K.reflect.contDiff.contDiffOn (K.maps hs)) j.succ hp
  rw [Frozen.partialD_succ,K.derivative hT hs hu hp,ContinuousLinearMap.comp_apply] at hh
  refine hh.trans ?_
  change fderivWithin ℝ u D (K.reflect p) (K.reflect (0,axis j)) = _
  rw [K.reflect_space]
  rfl

end Data
end Curvature.Einstein.Cone
