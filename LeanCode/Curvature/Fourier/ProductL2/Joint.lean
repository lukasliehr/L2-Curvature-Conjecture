import Curvature.Fourier.ProductL2.Separable

/-!
# Joint representatives of measurable maps to L²

Part 1, `st:fourier:product-L2`. Approximate the slice class to accuracy
2⁻ⁿ in a fixed dense sequence and sum successive differences. Their L²
norms are summable for every parameter, so the resulting joint version
represents every slice of a strongly measurable input. No outer
integrability hypothesis is needed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Fourier.ProductL2

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [SeparableSpace E] {ν : Measure Y}

private theorem sampled {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] (u : ι → Lp E 2 ν) {k : X → ι} (hk : Measurable k) :
    StronglyMeasurable (fun z : X × Y => u (k z.1) z.2) := by
  borelize E
  have hm : Measurable (fun z : ι × Y => u z.1 z.2) :=
    measurable_from_prod_countable_right fun i => (Lp.stronglyMeasurable (u i)).measurable
  exact (hm.comp ((hk.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable

variable [CompleteSpace E]

omit [SeparableSpace E] in
private theorem telescope {u : ℕ → Lp E 2 ν} {v : Lp E 2 ν}
    (hu : ∀ n, dist v (u n) < (1/2:ℝ)^n) (ht : Tendsto u atTop (𝓝 v)) :
    ∀ᵐ y ∂ν, (∑' n, (u (n+1) - u n) y) + u 0 y = v y := by
  have hs : Summable (fun n => ‖u (n+1) - u n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((summable_geometric_two.comp_injective Nat.succ_injective).add summable_geometric_two)
    intro n
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ v).trans
      (add_le_add ((dist_comm _ _).le.trans (hu _).le) ((dist_comm _ _).le.trans (hu _).le))
  have he : (∑' n, (u (n+1) - u n)) = v - u 0 := by
    have H := hs.of_norm.tendsto_sum_tsum_nat
    simp only [Finset.sum_range_sub] at H
    exact tendsto_nhds_unique H (ht.sub_const _)
  have he' := Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hs)
  rw [he] at he'
  filter_upwards [he',Lp.coeFn_sub v (u 0)] with y hy hy'
  rw [← hy, hy', Pi.sub_apply, sub_add_cancel]

theorem joint [SeparableSpace (Lp ℝ 2 ν)] {F : X → Lp E 2 ν} (hf : StronglyMeasurable F) :
    ∃ f : X × Y → E, StronglyMeasurable f ∧ ∀ x, (fun y => f (x,y)) =ᵐ[ν] F x := by
  letI := separable ν E
  have hd (b : Lp E 2 ν) : Measurable fun x => dist (F x) b := by
    simp only [dist_eq_norm]
    exact (hf.sub stronglyMeasurable_const).norm.measurable
  obtain ⟨k,hk,hb,ht⟩ := approximate F hd
  let u := denseSeq (Lp E 2 ν)
  let d (n : ℕ) (z : X × Y) := (u (k (n+1) z.1) - u (k n z.1)) z.2
  have hm (n : ℕ) : StronglyMeasurable (d n) :=
    sampled (fun i : ℕ × ℕ => u i.1 - u i.2) ((hk (n+1)).prodMk (hk n))
  exact ⟨fun z => (∑' n, d n z) + u (k 0 z.1) z.2,
    (StronglyMeasurable.tsum hm).add (sampled u (hk 0)),
    fun x => telescope (u := fun n => u (k n x)) (fun n => hb n x) (ht x)⟩

theorem joint_ae [SeparableSpace (Lp ℝ 2 ν)] {μ : Measure X}
    {F : X → Lp E 2 ν} (hf : AEStronglyMeasurable F μ) :
    ∃ f : X × Y → E, StronglyMeasurable f ∧ ∀ᵐ x ∂μ, (fun y => f (x,y)) =ᵐ[ν] F x := by
  obtain ⟨f,hm,he⟩ := joint hf.stronglyMeasurable_mk
  refine ⟨f,hm,?_⟩
  filter_upwards [hf.ae_eq_mk] with x hx
  rw [hx]
  exact he x

end Curvature.Fourier.ProductL2
