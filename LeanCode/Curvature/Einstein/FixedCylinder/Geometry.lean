import Curvature.Einstein.FixedCylinder.Bounds

/-!
# The oriented metric and the original bottom jets

For `st:a16-harmonic-overlap:model`, the reduced evolution for a
localized pair gives a time orientation on the open cone. The unit
normal is computed from its actual metric. Only the two canonical
arrays need to be identified with the original data on the base.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.FixedCylinder

open CanonicalSlab (initialMetric initialVelocity)
open CanonicalData (g₀ g₁)
open Iteration (Domain pathSize openSlab metricField timeJet Uniform)
open Reduction (State E)
open Sobolev (axis)

variable {Λ a T B₂ R τ : ℝ} {D A L : ℕ → ℝ} {h k h' k' : ConstraintFields.Field}
    {C : ℕ → ℕ → ℝ} {G : Iteration.Field E} {U : Iteration.Field State}

structure Development (τ a : ℝ) (M : ℕ → ℝ) (h k : ConstraintFields.Field)
    (V : Set X) (g : X → Sym 4) : Prop where
  opened : IsOpen V
  contains : ∀ t ∈ Icc (-τ) τ, ∀ x ∈ ball (0:Domain) (5/4), point t x ∈ V
  smooth : ContDiffOn ℝ ∞ g V
  signature : ∀ z ∈ V, Symmetric.negativeIndex (g z).val = 1 ∧
    Symmetric.positiveIndex (g z).val = 3 ∧ futureTimelike (g z) (Pi.single 0 1)
  vacuum : ∀ z ∈ V, Chart.ricci (metric g) z = 0 ∧
    ∀ i, scalarWave g (coordinate i) z = 0
  initial : ∀ x ∈ ball (0:Domain) (5/4), g (point 0 x) = g₀ h x ∧
    jet g (point 0 x) 0 = g₁ h k x
  future : ∀ x ∈ ball (0:Domain) (5/4), CanonicalData.normal (g (point 0 x)) = Pi.single 0 1 ∧
    metric g (point 0 x) (axis 0) (axis 0) = -1 ∧
    ∀ v : Domain, metric g (point 0 x) (axis 0) (point 0 v) = 0
  small : ∀ m, cylinderNorm τ m (fun z => g z - eta) ≤ ENNReal.ofReal (M m * a)

theorem fixed_cutoff :
    ∃ χ : Domain → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ ball 0 2 ∧
      (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧ ∀ x ∈ closedBall (0:Domain) (7/4), χ x = 1 := by
  obtain ⟨χ,hχ,hr,he,_,hs,_⟩ := compact_cutoff (isCompact_closedBall (0:Domain) (7/4))
    isOpen_ball (closedBall_subset_ball (by norm_num : (7:ℝ)/4 < 2))
  exact ⟨χ,hχ,hs,hr,fun _ hx => subset_of_mem_nhdsSet he hx⟩

theorem transfer (hΛ : 1 ≤ Λ) (hT : 0 < T) (ha : 0 ≤ a)
    (hp : ConstraintFields.Patch univ h' k')
    (hs : Uniform Λ T R C (initialMetric h') (initialVelocity h' k') G U)
    (hd : HasData (openSlab T) (metricField G) (g₀ h') (g₁ h' k'))
    (he : EqOn (g₀ h') (g₀ h) (ball (0:Domain) (7/4)))
    (he' : EqOn (g₁ h' k') (g₁ h k) (ball (0:Domain) (7/4)))
    (hv : ∀ z ∈ region T (Filled.cW hΛ), Chart.ricci (metric (metricField G)) z = 0 ∧
      ∀ i, scalarWave (metricField G) (coordinate i) z = 0)
    (hb : ∀ j m : ℕ, let τ := duration T (Filled.cW hΛ)
      pathSize (Icc (-τ) τ) m (timeJet τ j U) ≤ Filled.rates D C B₂ (inputCost L A) j m * a)
    (hx : ∀ x ∈ ball (0:Domain) (5/4), ‖initialMetric h' x - entryEquiv 4 eta‖ ≤ A 0 * a) :
    let τ := duration T (Filled.cW hΛ)
    Development τ a (cost τ B₂ D L C A) h k (region T (Filled.cW hΛ)) (metricField G) := by
  let c := Filled.cW hΛ
  have hc : 0 < c := Filled.cW_pos hΛ
  have P : CanonicalSlab.Initial T h' k' (metricField G) := ⟨hT,hp,hs.solves,hd⟩
  refine ⟨opened _ _,fun _ ht _ hy => cylinder hT hc (abs_le.mpr ht) hy,
    hs.solves.smooth.mono (slab _ hc),?_,hv,?_,?_,
    closed_bound hs (duration_mem hT hc) ha hb hx⟩
  · intro z hz
    let K := Filled.region hΛ
    have hm : metricField G z ∈ K.carrier := hs.values (slab T hc hz)
    obtain ⟨hn,hpos,_⟩ := K.signature hm
    exact ⟨hn,hpos,K.time_future hm⟩
  · intro x hy
    have hm : x ∈ ball (0:Domain) (7/4) := ball_subset_ball (by norm_num) hy
    have H := hd x (P.mem x)
    rw [jetWithin_eq (by rw [(Iteration.isOpen_openSlab T).interior_eq]; exact P.mem x
      : point 0 x ∈ interior (openSlab T))] at H
    exact ⟨H.1.trans (he hm),H.2.trans (he' hm)⟩
  · intro x _
    exact ⟨(CanonicalSlab.canonicalPatch hp).normal_initial P.zero P.data_eq (mem_univ x),
      P.unit x,P.normal x⟩

end Curvature.Einstein.FixedCylinder
