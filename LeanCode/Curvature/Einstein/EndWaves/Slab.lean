import Curvature.Einstein.EndWaves.Slab.Support

/-!
# Common reduced evolution for the truncated end

Step 3 of `st:fe001-1:waves`. Choose the time and the order bound
before the outer radius. The vacuum conclusion concerns the strict
region of dependence of the open annulus of agreement.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves

open CanonicalSlab (initial initialMetric initialVelocity strictRegion)
open CanonicalData (g₀ g₁)
open Reduction (E State)
open Iteration (Uniform openSlab metricField size)

namespace Slab

theorem size_two {p : ℕ} (hp : 2 ≤ p) {u : SpatialVector → State}
    (hu : Weighted.MemSobolev ⊤ p u) : size 2 u ≤ size p u :=
  ENNReal.toReal_mono hu.2.ne (Extension.Classical.Boundary.unweighted_mono _ _ hp)

theorem slice_bound {T H : ℝ} {C : ℕ → ℕ → ℝ} {G : Iteration.Field E}
    {U : Iteration.Field State} {h k : ConstraintFields.Field}
    (hT : 0 < T) (hu : Uniform 4 T H C (initialMetric h) (initialVelocity h k) G U)
    {p : ℕ} (hp : 2 ≤ p) (t : ℝ) (ht : t ∈ Icc (-(T/2)) (T/2)) :
    size p (U t) ≤ C 0 p * size p (initial h k) := by
  have ha : T/2 ∈ Ioo (0:ℝ) T := ⟨by linarith,by linarith⟩
  have hb := hu.high _ ha 0 p
  have he : Iteration.timeJet (T/2) 0 U = U := by
    funext t x
    simp [Iteration.timeJet]
  rw [he,Nat.add_zero,max_eq_right hp] at hb
  exact ((hu.smooth _ ha).size_le_pathSize isCompact_Icc p ht).trans hb

theorem annulus_vacuum (D : MaximalData) {s R Λ : ℝ}
    (c : Harmonic.ExteriorChart D.metric s Λ) {p : ℕ} {a b : ℝ → ConstraintFields.Field}
    (h : Truncated s p c.G (c.J D.k) a b) (hR : s+3+20 < R) :
    ConstraintFields.Vacuum (annulus (s+3) R) (a R) (b R) := by
  obtain ⟨he,hk⟩ := h.agree R hR
  apply vacuum_of_maximal D c (annulus_open _ _) _ he hk
  intro x hx
  exact c.mem_target.mpr ((by linarith : s < s+3).trans hx.1)

end Slab

/-- The order-p bound is uniform on the closed half-slab for all truncations.
Only the specified initial order is assumed finite. -/
theorem common_time (D : MaximalData) (haf : D.AsymptoticallyFlat) {m : ℕ}
    (hm : 1 ≤ m) (hP : D.P m < ⊤) :
    ∃ (s : ℝ) (c : Harmonic.ExteriorChart D.metric s (25/8))
      (h k : ℝ → ConstraintFields.Field) (T H M : ℝ) (C : ℕ → ℕ → ℝ),
      IsCompact c.y.sourceᶜ ∧ Truncated s (m+1) c.G (c.J D.k) h k ∧ 0 < T ∧ 1 ≤ M ∧
      ∀ R, s+3+20 < R → ∃ (G : Iteration.Field E) (U : Iteration.Field State),
        Uniform 4 T H C (initialMetric (h R)) (initialVelocity (h R) (k R)) G U ∧
        HasData (openSlab T) (metricField G) (g₀ (h R)) (g₁ (h R) (k R)) ∧
        (∀ t ∈ Icc (-(T/2)) (T/2), size (m+1) (U t) ≤ M) ∧
        ∀ x ∈ strictRegion T (Filled.cW (by norm_num : (1:ℝ) ≤ 4)) (annulus (s+3) R),
          Chart.ricci (metric (metricField G)) x = 0 := by
  obtain ⟨s,c,h,k,hc,hd⟩ := truncation D haf hP
  have hp : 2 ≤ m+1 := Nat.succ_le_succ hm
  obtain ⟨I,hI,H⟩ := (Slab.initial_controlled hd hp).sobolev
  obtain ⟨T,B,C,hT,_,_,hC,hslab⟩ :=
    CanonicalSlab.canonical_slab (by norm_num : (1:ℝ) ≤ 4) (zero_le_one.trans hI)
  refine ⟨s,c,h,k,T,B,max 1 (C 0 (m+1) * I),C,hc,hd,hT,le_max_left _ _,fun R hR => ?_⟩
  obtain ⟨hu,hi⟩ := H R hR
  obtain ⟨G,U,hs,he,hv⟩ := hslab (h R) (k R) (hd.patch R hR) (hd.range R hR)
    (Slab.decay hd hR) (Slab.all_orders hd hR) ((Slab.size_two hp hu).trans hi)
  have h₀ := hv _ (annulus_open _ _) (Slab.annulus_vacuum D c hd hR)
  refine ⟨G,U,hs,he,fun t ht => ?_,fun x hx => (h₀ x hx).1⟩
  exact (Slab.slice_bound hT hs hp t ht).trans
    ((mul_le_mul_of_nonneg_left hi (hC 0 (m+1)).le).trans (le_max_right _ _))

end Curvature.Einstein.EndWaves
