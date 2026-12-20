import Curvature.Extension.Ball.Density.Cauchy

/-!
# Extension of weak derivatives and passage of the estimates to the limit

Part 1, Lemma 4.31. We use the same function operator at every order.
For order one only the gradient sequence needs to be Cauchy. There is
no hypothesis or convergence requirement on the second derivatives of
an order-one input.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f g : Domain d → E} {c : Domain d} {R : ℝ} {p : ℝ≥0∞}
    {G : Domain d → Gradient d E} {T : Domain d → Hessian d E}

theorem orderedSize_congr {Ω : Opens (Domain d)}
    (he : f =ᵐ[volume.restrict (Ω : Set (Domain d))] g) :
    orderedSize Ω k p f G T = orderedSize Ω k p g G T := by
  simp only [orderedSize, eLpNorm_congr_ae he]

theorem OrderedData.change_value [NormedSpace ℝ E] {Ω : Opens (Domain d)}
    (h : OrderedData Ω k p f G T) (he : f =ᵐ[volume.restrict (Ω : Set (Domain d))] g) :
    OrderedData Ω k p g G T :=
  ⟨h.value.ae_eq he, h.first, h.second,
    fun hk ↦ ⟨(h.gradient hk).1.congr he,
      fun i ↦ ((h.gradient hk).2 i).congr he EventuallyEq.rfl⟩,
    fun hk i j ↦ (h.hessian hk i j).congr he EventuallyEq.rfl⟩

namespace Cutoff

variable [NeZero d] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (χ : Cutoff d) (hR : 0 < R) (hp : 1 ≤ p) (hpt : p < ⊤)

local notation "μB" => (volume.restrict (ball c R))

include hR hp hpt in
private theorem positive_order (hk : k = 1 ∨ k = 2)
    (hu : OrderedData (BallApprox.domain c R) k p f G T) :
    ∃ G' T', OrderedData ⊤ k p (χ.extend c R f) G' T' ∧
      orderedSize ⊤ k p (χ.extend c R f) G' T' ≤
        ENNReal.ofReal (χ.bound k R p) * orderedSize (BallApprox.domain c R) k p f G T := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hk₁ : 1 ≤ k := by omega
  have hk₂ : k ≤ 2 := by omega
  have hf : MemLp f p μB := hu.value
  have hg : MemLp G p μB := hu.first
  have ht : MemLp T p μB := hu.second
  obtain ⟨F, hF, h₀, h₁, h₂⟩ := ordered_approximation hk hR hp hpt hf hg ht
    (hu.gradient hk₁) (fun h ↦ hu.hessian h.ge)
  have a₀ (n) := memLp_ball_of_continuous (hF n).continuous p c R
  have a₁ (n) := memLp_ball_of_continuous (D₁_continuous (hF n)) p c R
  have a₂ (n) := memLp_ball_of_continuous (D₂_continuous (hF n)) p c R
  have hC := χ.smooth_cauchy hR hp hpt hk₂ hF (size_cauchy (F := F) hp a₀ hf h₀)
    (size_cauchy (F := (fun n ↦ D₁ (F n))) hp a₁ hg h₁) (fun h ↦ size_cauchy (F := (fun n ↦ D₂ (F n))) hp a₂ ht (h₂ (by omega)))
  let W := fun n ↦ χ.extend c R (F n)
  have hW (n) : MemLp (W n) p volume ∧ MemLp (D₁ (W n)) p volume ∧ MemLp (D₂ (W n)) p volume :=
    χ.smooth_mem hR hp hpt (hF n) c
  have hw : MemLp (χ.extend c R f) p volume := χ.memLp hR hp hpt hf
  have hl := χ.tendsto_value hR hp hpt a₀ hf h₀
  have hG : Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (D₁ (W q.1) - D₁ (W q.2)) p volume)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC (fun _ ↦ zero_le) ?_
    intro q
    dsimp only
    rw [orderedSize_top, if_pos hk₁]
    exact le_add_right (le_add_left le_rfl)
  obtain ⟨G', hg', hG'⟩ := exists_limit (F := fun n ↦ D₁ (W n)) hp (fun n ↦ (hW n).2.1) hG
  have hT : ∃ T' : Domain d → Hessian d E, MemLp T' p volume ∧
      (2 ≤ k → Tendsto (fun n ↦ eLpNorm (D₂ (W n) - T') p volume) atTop (𝓝 0)) := by
    by_cases h : 2 ≤ k
    · have hT' : Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (D₂ (W q.1) - D₂ (W q.2)) p volume)
          atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC (fun _ ↦ zero_le) ?_
        intro q
        dsimp only
        rw [orderedSize_top, if_pos h]
        exact le_add_left le_rfl
      obtain ⟨T', ht', he⟩ := exists_limit (F := fun n ↦ D₂ (W n)) hp (fun n ↦ (hW n).2.2) hT'
      exact ⟨T', ht', fun _ ↦ he⟩
    · exact ⟨0, MemLp.zero, fun h' ↦ (h h').elim⟩
  obtain ⟨T', ht', hT'⟩ := hT
  have hu' : OrderedData ⊤ k p (χ.extend c R f) G' T' := by
    refine ⟨by simpa using hw, by simpa using hg', by simpa using ht', fun _ ↦ ?_, fun h ↦ ?_⟩
    · exact gradient_closed (F := W) (A := fun n ↦ D₁ (W n)) hp hpt hw hg' (fun n ↦
        χ.weak_gradient hR (fun _ _ ↦ (hF n).contDiffAt)) hl hG'
    · exact hessian_closed (F := W) (B := fun n ↦ D₂ (W n)) hp hpt hw ht' (fun n ↦
        χ.weak_hessian hR (fun _ _ ↦ (hF n).contDiffAt)) hl (hT' h)
  refine ⟨G', T', hu', ?_⟩
  have hin := ordered_tendsto (A := fun n ↦ D₁ (F n)) (B := fun n ↦ D₂ (F n))
    (BallApprox.domain c R) k
    (size_tendsto (F := F) hp a₀ hf h₀) (size_tendsto (F := (fun n ↦ D₁ (F n))) hp a₁ hg h₁)
    (fun h ↦ size_tendsto (F := (fun n ↦ D₂ (F n))) hp a₂ ht (h₂ (by omega)))
  have hout : Tendsto (fun n ↦ orderedSize ⊤ k p (W n) (D₁ (W n)) (D₂ (W n)))
      atTop (𝓝 (orderedSize ⊤ k p (χ.extend c R f) G' T')) := by
    apply ordered_tendsto (F := W) (A := fun n ↦ D₁ (W n)) (B := fun n ↦ D₂ (W n))
    · simpa only [Opens.coe_top, Measure.restrict_univ] using!
        size_tendsto (F := W) hp (fun n ↦ (hW n).1) hw hl
    · simpa only [Opens.coe_top, Measure.restrict_univ] using!
        size_tendsto (F := fun n ↦ D₁ (W n)) hp (fun n ↦ (hW n).2.1) hg' hG'
    · intro h
      simpa only [Opens.coe_top, Measure.restrict_univ] using!
        size_tendsto (F := fun n ↦ D₂ (W n)) hp (fun n ↦ (hW n).2.2) ht' (hT' h)
  refine le_of_tendsto_of_tendsto hout
    (ENNReal.Tendsto.const_mul hin (.inr ENNReal.ofReal_ne_top)) ?_
  exact .of_forall fun n ↦ χ.smooth_bound hR hp hpt (hF n) hk₂

include hR hp hpt in
theorem ordered_extension (hk : k ≤ 2)
    (hu : OrderedData (BallApprox.domain c R) k p f G T) :
    ∃ G' T', OrderedData ⊤ k p (χ.extend c R f) G' T' ∧
      orderedSize ⊤ k p (χ.extend c R f) G' T' ≤
        ENNReal.ofReal (χ.bound k R p) * orderedSize (BallApprox.domain c R) k p f G T := by
  by_cases hk' : k = 0
  · subst k
    have hf : MemLp f p μB := hu.value
    refine ⟨0, 0, ⟨by simpa using χ.memLp hR hp hpt hf, MemLp.zero, MemLp.zero,
      fun h ↦ by omega, fun h ↦ by omega⟩, ?_⟩
    simpa [orderedSize, bound, BallApprox.domain] using (χ.extend_bound hR hp hpt hf.1).2
  · exact χ.positive_order hR hp hpt (by omega) hu

end Cutoff
end Curvature.Extension.Ball.Density
