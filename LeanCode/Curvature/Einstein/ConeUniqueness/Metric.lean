import Curvature.Einstein.ConeUniqueness.MetricEquation
import Curvature.Einstein.ConeUniqueness.Linear

/-!
# Metric uniqueness on a common signed side

For `st:a3-end-wave:cones` (2), project the difference onto the ten
orthonormal matrix coordinates. The two metrics may have different
domains. Take the intersection and restrict the initial derivatives
before comparing them.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cone
open Wave (Eucl Point)
open Sobolev (axis)

variable {D D' W V : Set X} {g h : X → Sym 4}

/-- The reduced equation only needs to be given on the interior of
a closed side. The wave identity then holds also on its faces. -/
theorem equation_from_interior (hu : UniqueDiffOn ℝ D) (hc : D ⊆ closure (interior D))
    (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular)
    (he : ∀ x ∈ interior D, reducedAt g x) : Equation D reducedSource g := by
  intro x hx i j
  have hh := reducedSource_smooth (p := jetWithin D g) hg hd (jetWithin_smooth hu hg)
  have he' : EqOn (fun y => waveWithin D g y i j)
      (fun y => (reducedSource (g y) (jetWithin D g y)).val i j) (interior D) := by
    intro y hy
    simp only [waveWithin_eq hy,jetWithin_eq hy]
    exact (reducedAt_iff isOpen_interior (hg.mono interior_subset)
      (hd.mono_left interior_subset) hy).mp (he _ hy) i j
  exact he'.of_subset_closure (waveWithin_smooth hu hg hd i j).continuousOn
    (symmetric_entry hh i j).continuousOn interior_subset hc hx

theorem equation_restrict (hu : UniqueDiffOn ℝ D') (hc : D' ⊆ closure (interior D'))
    (hs : D' ⊆ D) (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular)
    (he : ∀ x ∈ D, reducedWithinAt D g x) : Equation D' reducedSource g :=
  equation_from_interior hu hc (hg.mono hs) (hd.mono_left hs) fun _ hx =>
    (reducedWithinAt_iff hg hd (interior_mono hs hx)).mp (he _ (hs (interior_subset hx)))

theorem jet_restrict (hu : UniqueDiffOn ℝ D') (hs : D' ⊆ D)
    (hg : ContDiffOn ℝ ∞ g D) {x : X} (hx : x ∈ D') :
    jetWithin D' g x = jetWithin D g x := by
  have hd := (hg.differentiableOn (by simp) _ (hs hx)).hasFDerivWithinAt
  funext i
  exact DFunLike.congr_fun ((hd.mono hs).fderivWithin (hu _ hx)) _

namespace Data
open Difference

variable (K : Data)

/-- The speed bound is needed only for the principal metric g. -/
theorem metric_unique (hs : K.closed ⊆ D) (hu : UniqueDiffOn ℝ D)
    (hc : D ⊆ closure (interior D))
    (hg : Solves D reducedSource g) (hh : Solves D reducedSource h)
    (ha : MapsTo g K.closed admissible) (hv : K.Speed g)
    (h₀ : ∀ y ∈ ball K.center K.radius, g (point 0 y) = h (point 0 y))
    (h₁ : ∀ y ∈ ball K.center K.radius,
      jetWithin D g (point 0 y) 0 = jetWithin D h (point 0 y) 0) : EqOn g h K.closed := by
  obtain ⟨B,hB,he⟩ := metric_linear hu hg.smooth hg.values hg.equation
    hh.smooth hh.values hh.equation
  have hb (y) (hy : y ∈ ball K.center K.radius) : column g h (point 0 y) = 0 := by
    rw [column,h₀ _ hy,sub_self,map_zero]
  have ht (y) (hy : y ∈ ball K.center K.radius) :
      dₐ D (column g h) 0 (point 0 y) = 0 := by
    rw [column_derivative hu hg.smooth hh.smooth (hs (K.base_mem (ball_subset_closedBall hy))),
      h₁ _ hy,sub_self,map_zero]
  have hh' := K.linear_vanishes hs hu hc hg.smooth hg.values ha hv
    (column_smooth hg.smooth hh.smooth) hB.continuousOn he hb ht
  intro x hx
  exact sub_eq_zero.mp (coordinates.injective ((hh' x hx).trans (map_zero coordinates).symm))

theorem metric_unique_two (hs : K.closed ⊆ D) (hs' : K.closed ⊆ D')
    (hu : UniqueDiffOn ℝ (D ∩ D')) (hc : D ∩ D' ⊆ closure (interior (D ∩ D')))
    (hg : ContDiffOn ℝ ∞ g D) (hgd : MapsTo g D regular)
    (he : ∀ x ∈ D, reducedWithinAt D g x)
    (hh : ContDiffOn ℝ ∞ h D') (hhd : MapsTo h D' regular)
    (he' : ∀ x ∈ D', reducedWithinAt D' h x)
    (ha : MapsTo g K.closed admissible) (hv : K.Speed g)
    (h₀ : ∀ y ∈ ball K.center K.radius, g (point 0 y) = h (point 0 y))
    (h₁ : ∀ y ∈ ball K.center K.radius,
      jetWithin D g (point 0 y) 0 = jetWithin D' h (point 0 y) 0) : EqOn g h K.closed := by
  have hk := subset_inter hs hs'
  refine K.metric_unique hk hu hc
    ⟨hg.mono inter_subset_left,hgd.mono_left inter_subset_left,
      equation_restrict hu hc inter_subset_left hg hgd he⟩
    ⟨hh.mono inter_subset_right,hhd.mono_left inter_subset_right,
      equation_restrict hu hc inter_subset_right hh hhd he'⟩ ha hv h₀ ?_
  intro y hy
  have hm := hk (K.base_mem (ball_subset_closedBall hy))
  rw [jet_restrict hu inter_subset_left hg hm,jet_restrict hu inter_subset_right hh hm,h₁ _ hy]

theorem interior_sign {x : X} (hx : x ∈ interior K.side) : 0 < K.sign * x 0 := by
  let f := fun r => K.reflect (r,spacePart x)
  have hf : Continuous f := K.reflect.continuous.comp (continuous_id.prodMk continuous_const)
  have hh : K.side ∈ 𝓝 (f (K.sign * x 0)) := by
    rw [show f (K.sign * x 0) = x from K.reflect_involutive x]
    exact mem_interior_iff_mem_nhds.mp hx
  have he : f ⁻¹' K.side = Ici 0 := by
    ext r
    simp only [f,side,mem_preimage,mem_setOf_eq,reflect_apply,point_time,← mul_assoc,K.sign_sq,
      one_mul,mem_Ici]
  have hm := hf.continuousAt.preimage_mem_nhds hh
  rw [he,← mem_interior_iff_mem_nhds,interior_Ici] at hm
  exact hm

/-- Registration application. The metrics are smooth on an open set,
while their reduced equations are needed only strictly on one side. -/
theorem metric_unique_open (ho : IsOpen W) (hs : K.closed ⊆ W)
    (hg : ContDiffOn ℝ ∞ g W) (hgd : MapsTo g W regular)
    (he : ∀ x ∈ W, 0 < K.sign * x 0 → reducedAt g x)
    (hh : ContDiffOn ℝ ∞ h W) (hhd : MapsTo h W regular)
    (he' : ∀ x ∈ W, 0 < K.sign * x 0 → reducedAt h x)
    (ha : MapsTo g K.closed admissible) (hv : K.Speed g)
    (h₀ : ∀ y ∈ ball K.center K.radius, g (point 0 y) = h (point 0 y))
    (h₁ : ∀ y ∈ ball K.center K.radius,
      jet g (point 0 y) 0 = jet h (point 0 y) 0) : EqOn g h K.closed := by
  have hk := subset_inter K.closed_side hs
  have hu := K.uniqueDiff ho
  have hc := K.dense ho
  have hs' (x) (hx : x ∈ interior (K.side ∩ W)) :=
    K.interior_sign (interior_mono inter_subset_left hx)
  refine K.metric_unique hk hu hc
    ⟨hg.mono inter_subset_right,hgd.mono_left inter_subset_right,
      equation_from_interior hu hc (hg.mono inter_subset_right) (hgd.mono_left inter_subset_right)
        (fun x hx => he x (interior_subset hx).2 (hs' _ hx))⟩
    ⟨hh.mono inter_subset_right,hhd.mono_left inter_subset_right,
      equation_from_interior hu hc (hh.mono inter_subset_right) (hhd.mono_left inter_subset_right)
        (fun x hx => he' x (interior_subset hx).2 (hs' _ hx))⟩ ha hv h₀ ?_
  intro y hy
  have hm := hk (K.base_mem (ball_subset_closedBall hy))
  have hi : point 0 y ∈ interior W := ho.interior_eq.symm ▸ hm.2
  rw [jet_restrict hu inter_subset_right hg hm,jet_restrict hu inter_subset_right hh hm,
    jetWithin_eq hi,jetWithin_eq hi,h₁ _ hy]

end Data
end Curvature.Einstein.Cone
