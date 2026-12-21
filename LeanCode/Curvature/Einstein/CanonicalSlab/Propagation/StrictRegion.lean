import Curvature.Einstein.State.Wave.Coordinates
import Curvature.Einstein.ConeUniqueness
import Curvature.Einstein.FilledRegions
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The strict domain of dependence of the initial constraints

For `st:fm029-7:canonical-slab`, the distance is an extended distance.
The same cone selection works for the empty complement. Points at time
zero use the positive sign and a cone of zero height.
-/

open Filter Module Set Metric
open scoped ENNReal Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.CanonicalSlab

open Sobolev (axis Domain)
open Iteration (openSlab isOpen_openSlab)

variable {T c Λ t : ℝ} {O : Set (Domain 3)} {x : X} {g : X → Sym 4}

def strictRegion (T c : ℝ) (O : Set (Domain 3)) : Set X :=
  {x | x ∈ openSlab T ∧ ENNReal.ofReal (c * |x 0|) < infEDist (spacePart x) Oᶜ}

theorem strictRegion_open (T c : ℝ) (O : Set (Domain 3)) : IsOpen (strictRegion T c O) := by
  have ht : Continuous (fun x : X => x 0) := (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous
  have hs : Continuous spacePart := (spacetime.symm.continuous.snd : Continuous
    (fun v => (spacetime.symm v).2))
  exact (isOpen_openSlab T).inter (isOpen_lt
    (ENNReal.continuous_ofReal.comp (continuous_const.mul ht.abs))
    (continuous_infEDist.comp hs))

@[simp] theorem strictRegion_univ (T c : ℝ) : strictRegion T c univ = openSlab T := by
  ext x
  simp [strictRegion,ENNReal.ofReal_lt_top]

@[simp] theorem strictRegion_empty (T c : ℝ) : strictRegion T c ∅ = ∅ := by
  ext x
  simp [strictRegion,infEDist_zero_of_mem (mem_univ _)]

theorem strictRegion_point (T c t : ℝ) (O : Set (Domain 3)) (y : Domain 3) :
    point t y ∈ strictRegion T c O ↔
      |t| < T ∧ ENNReal.ofReal (c * |t|) < infEDist y Oᶜ := by
  simp only [strictRegion,openSlab,mem_setOf_eq,point_time,spacePart_point,mem_Ioo,abs_lt]

theorem radius_exists (hc : 0 < c) (hx : x ∈ strictRegion T c O) :
    ∃ r : ℝ, c * |x 0| < r ∧ closedBall (spacePart x) r ⊆ O := by
  obtain ⟨r,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx.2
  refine ⟨r,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hc.le (abs_nonneg _))).mp h₁,?_⟩
  intro y hy
  by_contra hn
  have hh := infEDist_le_edist_of_mem (x := spacePart x) (show y ∈ Oᶜ from hn)
  rw [edist_dist,dist_comm] at hh
  exact h₂.not_ge (hh.trans (ENNReal.ofReal_le_ofReal (mem_closedBall.mp hy)))

theorem cone_exists (hc : 0 < c) (hx : x ∈ strictRegion T c O) :
    ∃ K : Cone.Data, K.speed = c ∧ K.closed ⊆ openSlab T ∧ x ∈ K.closed ∧
      closedBall K.center K.radius ⊆ O := by
  obtain ⟨r,hr,hO⟩ := radius_exists hc hx
  obtain ⟨ε,hε,he⟩ : ∃ ε : ℝ, (ε = -1 ∨ ε = 1) ∧ ε * x 0 = |x 0| := by
    rcases le_total 0 (x 0) with h|h
    · exact ⟨1,Or.inr rfl,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,Or.inl rfl,by rw [neg_one_mul,abs_of_nonpos h]⟩
  have hr' := (mul_nonneg hc.le (abs_nonneg _)).trans_lt hr
  let K : Cone.Data := ⟨spacePart x,c,r,|x 0|,ε,hc,hr',abs_nonneg _,
    (lt_div_iff₀ hc).mpr (by rwa [mul_comm]),hε⟩
  refine ⟨K,rfl,?_,?_,hO⟩
  · intro y hy
    have hh : |x 0| < T := abs_lt.mpr hx.1
    have hm : |y 0| = K.sign * y 0 := by
      conv_lhs => rw [← one_mul |y 0|,← K.abs_sign,← abs_mul,abs_of_nonneg hy.1.1]
    exact abs_lt.mp ((hm.trans_le hy.1.2).trans_lt hh)
  · change ε * x 0 ∈ Icc 0 |x 0| ∧ dist (spacePart x) (spacePart x) ≤ r - c * |x 0|
    rw [he,dist_self]
    exact ⟨right_mem_Icc.mpr (abs_nonneg _),sub_nonneg.mpr hr.le⟩

end Curvature.Einstein.CanonicalSlab
