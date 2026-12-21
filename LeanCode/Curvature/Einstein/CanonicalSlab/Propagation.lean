import Curvature.Einstein.CanonicalSlab.Propagation.StrictRegion
import Curvature.Einstein.Harmonic

/-!
# Propagation of the canonical gauge and vacuum equations

For `st:fm029-7:canonical-slab`, the initial constraints have already
given the two vanishing gauge traces. Select a finite cone for each
point of the strict region, then use openness to differentiate the
vanishing gauge there. Both conclusions use the same local metric.
-/

open Filter Module Set Metric
open scoped ENNReal Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.CanonicalSlab

open Sobolev (axis Domain)
open Iteration (openSlab isOpen_openSlab)

variable {T c Λ t : ℝ} {O : Set (Domain 3)} {x : X} {g : X → Sym 4}

variable (hΛ : 1 ≤ Λ) (hg : ContDiffOn ℝ ∞ g (openSlab T))
    (hd : MapsTo g (openSlab T) (Filled.K Λ)) (he : ∀ x ∈ openSlab T, reducedAt g x)
    (h₀ : ∀ y ∈ O, ∀ i, C g i (point 0 y) = 0)
    (h₁ : ∀ y ∈ O, ∀ i, fderiv ℝ (C g i) (point 0 y) (axis 0) = 0)

include hΛ hg hd he h₀ h₁

theorem gauge_zero (hx : x ∈ strictRegion T (Filled.cW hΛ) O) : ∀ i, C g i x = 0 := by
  obtain ⟨K,hK,hS,hx',hB⟩ := cone_exists (Filled.cW_pos hΛ) hx
  have ha : MapsTo g (openSlab T) admissible := fun _ hz => (Filled.region hΛ).subset (hd hz)
  have hr : MapsTo g (openSlab T) regular := ha.mono_right admissible_regular
  have hi {y} (hy : y ∈ openSlab T) : y ∈ interior (openSlab T) :=
    (isOpen_openSlab T).interior_eq.symm ▸ hy
  have he' (y) (hy : y ∈ openSlab T) : reducedWithinAt (openSlab T) g y :=
    (reducedWithinAt_iff hg hr (hi hy)).mpr (he _ hy)
  have hv : K.Speed g := fun y hy v hz =>
    (Filled.K_causal hΛ (hd (hS hy)) v hz.le).trans_eq hK.symm
  have H := K.gauge_vanishes hS (isOpen_openSlab T).uniqueDiffOn
    (fun _ hz => subset_closure (hi hz)) hg hr he' (ha.mono_left hS) hv
  have hm (y) (hy : y ∈ ball K.center K.radius) :
      point 0 y ∈ interior (openSlab T) := hi (hS (K.base_mem (ball_subset_closedBall hy)))
  intro i
  rw [← (CWithin_germ (g := g) (hi hx.1) i).eq_of_nhds]
  refine H ?_ ?_ x hx' i
  · intro y hy j
    rw [(CWithin_germ (g := g) (hm _ hy) j).eq_of_nhds]
    exact h₀ _ (hB (ball_subset_closedBall hy)) _
  · intro y hy j
    rw [CWithin_deriv (hm _ hy)]
    exact h₁ _ (hB (ball_subset_closedBall hy)) _

theorem propagation :
    ∀ x ∈ strictRegion T (Filled.cW hΛ) O,
      Chart.ricci (metric g) x = 0 ∧ ∀ i, scalarWave g (coordinate i) x = 0 := by
  intro x hx
  have hr : MapsTo g (openSlab T) regular := fun _ hz => (Filled.region hΛ).unit (hd hz)
  have hh {y} (hy : y ∈ strictRegion T (Filled.cW hΛ) O) := gauge_zero hΛ hg hd he h₀ h₁ hy
  have hz : covector g =ᶠ[𝓝 x] 0 := by
    filter_upwards [(strictRegion_open _ _ _).mem_nhds hx] with y hy
    simp [covector,hh hy]
  have hcov (u v : X) : Chart.oneFormD (metric g) (covector g) x u v = 0 := by
    rw [Chart.oneFormD_apply,hz.fderiv_eq,hz.eq_of_nhds]
    simp
  refine ⟨?_,(harmonic_iff (hr hx.1)).mp (hh hx)⟩
  have h := (reduced_iff (isOpen_openSlab T) hg hr hx.1).mp (he _ hx.1)
  exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => by
    rw [h u v,hcov,hcov,add_zero,mul_zero]
    rfl

theorem propagation_point (ht : |t| < T) {y : Domain 3}
    (hy : ENNReal.ofReal (Filled.cW hΛ * |t|) < infEDist y Oᶜ) :
    Chart.ricci (metric g) (point t y) = 0 ∧
      ∀ i, scalarWave g (coordinate i) (point t y) = 0 :=
  propagation hΛ hg hd he h₀ h₁ _ ((strictRegion_point _ _ _ _ _).mpr ⟨ht,hy⟩)

omit h₀ h₁ in
theorem propagation_univ (hbase : ∀ y i, C g i (point 0 y) = 0)
    (htime : ∀ y i, fderiv ℝ (C g i) (point 0 y) (axis 0) = 0) :
    ∀ x ∈ openSlab T, Chart.ricci (metric g) x = 0 ∧ ∀ i, scalarWave g (coordinate i) x = 0 := by
  simpa only [strictRegion_univ] using propagation (O := univ) hΛ hg hd he
    (fun y _ => hbase y) (fun y _ => htime y)

end Curvature.Einstein.CanonicalSlab
