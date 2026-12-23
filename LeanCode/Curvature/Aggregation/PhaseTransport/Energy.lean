import Curvature.Aggregation.PhaseTransport.LocalRules
import Curvature.Optical.PhaseSlab.Norms
import Curvature.Optical.PhaseSlab.ScreenFrames
import Curvature.Optical.PhaseSlab.Weak

/-!
# The derivative of the observer length of a spatial complex tensor

Energy part of Lemma `st:aggregation:phase`. In a local orthonormal frame `T, N_ν, e₀, e₁` the
squared length is the sum of the squares of the components. The derivatives of the frame vectors
have an antisymmetric matrix on the spatial indices, by the metric rule, and drop out of the sum.
Components with an index `T` vanish because the tensor is spatial.
-/

open Filter MeasureTheory Metric Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PhaseTransport

open Angular (Space Sphere ChartPlane)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.ClosedData (coords)
open Optical.Slab (side coord)
open Observer (OrthoFrame)
open Function (update)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} (P : PositivePhase D ChartPlane (univ : Set Sphere)) (ν : Sphere)
    {r : ℕ} {p : ℝ × M}

section Frame

include P ν in
/-- The metric in an observer frame which starts with `T`. -/
theorem frame_metric (hp : p.1 ∈ J.carrier) {c : Basis (Fin 4) ℝ (ℝ × E)} (h0 : c 0 = D.T p)
    (hc : OrthoFrame (observer D p).toBilinForm c) {a : Fin 4} (ha : a ≠ 0) :
    (∀ V, c.repr V a = D.metric p V (c a)) ∧
      ∀ b, D.metric p (c b) (c a) = if b = a then 1 else 0 := by
  have h1 : D.metric p (D.T p) (D.T p) = -1 := (P.laws hp (mem_univ ν)).TT
  have ho (b d : Fin 4) : observer D p (c b) (c d) = if b = d then 1 else 0 := hc b d
  have h2 : D.metric p (D.T p) (c a) = 0 := by
    have h3 := ho 0 a
    rw [if_neg ha.symm,h0,observer_apply,h1] at h3
    linarith
  have h3 (V : ℝ × E) : observer D p V (c a) = D.metric p V (c a) := by
    rw [observer_apply,h2]
    ring
  refine ⟨fun V => ?_,fun b => (h3 _).symm.trans (ho b a)⟩
  rw [← h3]
  conv_rhs => rw [← c.sum_repr V]
  rw [map_sum,sum_apply]
  simp only [map_smul,smul_apply,ho,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

include P ν in
/-- Near an interior point there is a differentiable observer frame which starts with `T`. -/
theorem exists_local_frame (hp : p.1 ∈ interior J.carrier) :
    ∃ (b : Fin 4 → ℝ × M → ℝ × E) (b' : Fin 4 → ℝ × E →L[ℝ] ℝ × E) (W : Set (ℝ × E)),
      W ∈ 𝓝 (coords (preferred p) p) ∧ W ⊆ region J (preferred (E := E) p) ∧
      (∀ a, HasFDerivWithinAt (rep (preferred p) (b a)) (b' a) (side J.carrier E)
        (coords (preferred p) p)) ∧
      ∀ q : ℝ × M, q.1 ∈ J.carrier → q.2 ∈ (preferred (E := E) p).source →
        coords (preferred p) q ∈ W → ∃ c : Basis (Fin 4) ℝ (ℝ × E), (∀ a, c a = b a q) ∧
          c 0 = D.T q ∧ OrthoFrame (observer D q).toBilinForm c := by
  have hJ : p.1 ∈ J.carrier := interior_subset hp
  have hχ := preferred_atlas (E := E) p
  have hz := point_region (E := E) hJ
  have hn : region J (preferred (E := E) p) ∈ 𝓝 (coords (preferred p) p) :=
    region_interior hp hz.2.2
  obtain ⟨e₀,he₀⟩ := exists_frame P hJ (mem_univ ν)
  obtain ⟨e,W,hW,hzW,-,hs,hf⟩ := exists_smooth_frame P hJ (mem_univ ν) he₀
  have hWn : region J (preferred (E := E) p) ∩ W ∈ 𝓝 (coords (preferred p) p) :=
    inter_mem hn (hW.mem_nhds hzW)
  let b : Fin 4 → ℝ × M → ℝ × E := ![D.T,fun q => P.N q ν,e 0,e 1]
  have h1 (B : Fin 2) : HasFDerivWithinAt (rep (preferred p) (e B))
      (fderivWithin ℝ (rep (preferred p) (e B)) (side J.carrier E) (coords (preferred p) p))
        (side J.carrier E) (coords (preferred p) p) :=
    (((hs B).contDiffAt hWn).differentiableAt (by simp)).differentiableWithinAt.hasFDerivWithinAt
  refine ⟨b,fun a => fderivWithin ℝ (rep (preferred p) (b a)) (side J.carrier E)
    (coords (preferred p) p),_,hWn,inter_subset_left,fun a => ?_,fun q hq hy hqW => ?_⟩
  · fin_cases a
    · exact (vector_chart (Dispersive.Rays.joint_T (P := P)) hχ).has hz ν
    · exact (vector_chart (Dispersive.Rays.joint_N (P := P)) hχ).has hz ν
    · exact h1 0
    · exact h1 1
  · obtain ⟨c,h2,h3,h4,h5,h6⟩ := ScreenFrame.extend P (hf q hq hy hqW.2) hq (mem_univ ν)
    refine ⟨c,fun a => ?_,h2,h6⟩
    fin_cases a
    exacts [h2,h3,h4,h5]

end Frame

include P ν in
/-- The derivative of the squared observer length of a spatial complex tensor field. -/
theorem size_rule {U : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℂ} (hp : p.1 ∈ interior J.carrier)
    (hU : DifferentiableAt ℝ (repC (preferred p) U) (coords (preferred p) p))
    (hT : ∀ q : ℝ × M, q.1 ∈ J.carrier → ∀ m : Fin r → ℝ × E, (∃ i, m i = D.T q) → U q m = 0) :
    ∃ A : ℝ × E →L[ℝ] ℝ, HasFDerivAt (coord (preferred p) fun q => size D q (U q) ^ 2) A
      (coords (preferred p) p) ∧ ∀ X, A X = 2 * (hermitian D p (covC D p U X) (U p)).re := by
  have hJ : p.1 ∈ J.carrier := interior_subset hp
  obtain ⟨b,b',W,hW,hWJ,hb,hf⟩ := exists_local_frame P ν hp
  have hχ := preferred_atlas (E := E) p
  have hx := preferred_source (E := E) p
  have hS : side J.carrier E ∈ 𝓝 (coords (preferred p) p) :=
    mem_of_superset hW (hWJ.trans inter_subset_left)
  choose A hA hA' using fun I : Fin r → Fin 4 => eval_rule_at hJ hU.hasFDerivAt.hasFDerivWithinAt
    (Y := fun i => b (I i)) (Y' := fun i => b' (I i)) fun i => hb (I i)
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun I _ => ((hA I).hasFDerivAt hS).norm_sq
  have h2 : coord (preferred p) (fun q => size D q (U q) ^ 2) =ᶠ[𝓝 (coords (preferred p) p)]
      fun w => ∑ I : Fin r → Fin 4, ‖repC (preferred p) U w fun i =>
        rep (preferred p) (b (I i)) w‖ ^ 2 := by
    filter_upwards [hW] with w hw
    obtain ⟨q,hq,hy,rfl⟩ := region_point (hWJ hw)
    obtain ⟨c,h3,-,h4⟩ := hf q hq hy hw
    rw [coord_apply hy,size_sq D hq h4]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [repC_eval hχ ((preferred (E := E) p).map_source hy),coord_apply hy]
    simp only [h3]
  refine ⟨_,h1.congr_of_eventuallyEq h2,fun X => ?_⟩
  obtain ⟨c,h3,h4,h5⟩ := hf p hJ hx (mem_of_mem_nhds hW)
  let f : (Fin r → Fin 4) → ℂ := fun I => U p fun i => b (I i) p
  let V : Fin 4 → ℝ × E := fun a => frameD D p (b a p) (b' a) X
  let B : Fin 4 → Fin 4 → ℝ := fun a k => c.repr (V a) k
  have h6 (a k : Fin 4) (ha : a ≠ 0) (hk : k ≠ 0) : B a k = -B k a := by
    have h7 : D.metric p (V a) (b k p) + D.metric p (b a p) (V k) = 0 := by
      refine metric_rule_at hJ (hb a) (hb k) (c := if a = k then 1 else 0) ?_ ?_ X
      · filter_upwards [mem_nhdsWithin_of_mem_nhds hW] with w hw
        obtain ⟨q,hq,hy,rfl⟩ := region_point (hWJ hw)
        obtain ⟨c',h7,h8,h9⟩ := hf q hq hy hw
        rw [rep_coords hy,rep_coords hy,D.metricIn_frame hχ hy,← h7,← h7]
        exact (frame_metric P ν hq h8 h9 hk).2 a
      · rw [← h3,← h3]
        exact (frame_metric P ν hJ h4 h5 hk).2 a
    have h8 : B a k = D.metric p (V a) (b k p) := by
      rw [← h3 k]
      exact (frame_metric P ν hJ h4 h5 hk).1 (V a)
    have h9 : B k a = D.metric p (b a p) (V k) := by
      rw [metric_comm hJ,← h3 a]
      exact (frame_metric P ν hJ h4 h5 ha).1 (V k)
    rw [h8,h9]
    exact eq_neg_of_add_eq_zero_left h7
  have h7 (I : Fin r → Fin 4) (i : Fin r) : U p (update (fun i => b (I i) p) i (V (I i))) =
      ∑ k, B (I i) k • f (update I i k) := by
    let K := (U p).toContinuousLinearMap (fun i => b (I i) p) i
    have h8 : K (∑ k, B (I i) k • c k) = ∑ k, B (I i) k • K (c k) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
    have h9 : ∑ k, B (I i) k • c k = V (I i) := c.sum_repr (V (I i))
    rw [h9] at h8
    refine h8.trans (Finset.sum_congr rfl fun k _ => congrArg (B (I i) k • ·) ?_)
    refine congrArg (U p) (funext fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self,Function.update_self,h3]
    · rw [Function.update_of_ne hj,Function.update_of_ne hj]
  have h8 (I : Fin r → Fin 4) : (∃ i, I i = 0) → f I = 0 := fun ⟨i,hi⟩ =>
    hT p hJ _ ⟨i,by rw [hi,← h3 0,h4]⟩
  have h9 : ∑ I, inner ℝ (f I) (∑ i, U p (update (fun i => b (I i) p) i (V (I i)))) = 0 := by
    simp only [h7,inner_sum,real_inner_smul_right]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => antisymm_slot h8 h6 i
  have h10 : (hermitian D p (covC D p U X) (U p)).re =
      ∑ I, inner ℝ (f I) (covC D p U X fun i => b (I i) p) := by
    rw [hermitian_re,pair_eq D hJ h5]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [h3]
    exact real_inner_comm _ _
  have h11 (I : Fin r → Fin 4) : (2 • (innerSL ℝ (repC (preferred p) U (coords (preferred p) p)
      fun i => rep (preferred p) (b (I i)) (coords (preferred p) p))).comp (A I)) X =
        2 * (inner ℝ (f I) (covC D p U X fun i => b (I i) p) +
          inner ℝ (f I) (∑ i, U p (update (fun i => b (I i) p) i (V (I i))))) := by
    rw [← inner_add_right,← hA' I X]
    simp only [repC_preferred,rep_preferred]
    exact two_nsmul _ |>.trans (two_mul _).symm
  have h12 (L : (Fin r → Fin 4) → ℝ × E →L[ℝ] ℝ) : (∑ I, L I) X = ∑ I, L I X := sum_apply _ _ _
  refine (h12 _).trans ?_
  simp only [h11]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,h9,add_zero,h10]

/-- The energy identity along an integral curve. -/
theorem size_curve {U : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℂ} {γ : ℝ → ℝ × M} {t : ℝ} {X : ℝ × E}
    (P : PositivePhase D ChartPlane (univ : Set Sphere)) (ν : Sphere)
    (hp : (γ t).1 ∈ interior J.carrier)
    (hU : DifferentiableAt ℝ (repC (preferred (γ t)) U) (coords (preferred (γ t)) (γ t)))
    (hT : ∀ q : ℝ × M, q.1 ∈ J.carrier → ∀ m : Fin r → ℝ × E, (∃ i, m i = D.T q) → U q m = 0)
    (hγ : HasMFDerivAt 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight X)) :
    HasDerivAt (fun s => size D (γ s) (U (γ s)) ^ 2)
      (2 * (hermitian D (γ t) (covC D (γ t) U X) (U (γ t))).re) t := by
  obtain ⟨A,h1,h2⟩ := size_rule P ν hp hU hT
  have h3 : HasFDerivAt (fun s => coords (preferred (E := E) (γ t)) (γ s))
      ((1 : ℝ →L[ℝ] ℝ).smulRight X) t := by
    have h4 := hγ.2
    simp at h4
    exact h4
  have h4 := (h1.comp t h3).hasDerivAt
  have h5 : A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight X) 1 =
      2 * (hermitian D (γ t) (covC D (γ t) U X) (U (γ t))).re := by
    rw [← h2 X]
    exact congrArg A (one_smul ℝ X)
  rw [h5] at h4
  refine h4.congr_of_eventuallyEq ?_
  have h6 : ∀ᶠ s in 𝓝 t, (γ s).2 ∈ (preferred (E := E) (γ t)).source :=
    (continuous_snd.continuousAt.comp hγ.continuousAt).preimage_mem_nhds
      ((preferred (E := E) (γ t)).open_source.mem_nhds (preferred_source (γ t)))
  filter_upwards [h6] with s hs
  exact (coord_apply hs fun q => size D q (U q) ^ 2).symm

end Curvature.Aggregation.PhaseTransport
