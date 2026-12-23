import Curvature.ProductSlab.Completed.SecondArray

/-!
# The comparison of the two Hessians in the second completion

For `st:fd160-1:path-limit`. The bounds `½‖∇²u‖ ≤ ‖d²u‖ ≤ 2‖∇²u‖` hold for compact smooth elements
at every time of the chart. A dense sequence with converging arrays almost everywhere gives the
upper bound for all elements of `E_*`, and the upper bound for the differences gives the lower one.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev (axis Gradient)
open _root_.Curvature.Sobolev.Homogeneous (Test)
open Restart.Completed (HomOne Square Energy Graph Hessians graphTest graph_dense leafVolume
  leafVolume_ac leafHessian frameArr sizeTwo metricSlope graphConstant graph_equivalence gradientL)
open Wave.Normal

section Constant

variable {S : ℝ} (W : Window S) {θ : Ioc (0:ℝ) 1}

/-- A compact smooth function on the slice as a function on the strip which is constant in time. -/
theorem constField (φ : Test ℂ) : StripField W.a W.b fun z : ℝ × Space => φ z.2 := by
  refine ⟨W.lt,(φ.contDiff.comp contDiff_snd).contDiffOn,?_⟩
  obtain ⟨R,hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨R,fun t _ x hx => ?_⟩
  by_contra h
  exact absurd (mem_closedBall_zero_iff.mp (hR (subset_tsupport _ h))) (not_le.mpr hx)

theorem constField_graph (φ ψ : Test ℂ) (t : W.J) :
    (constField W φ).graph (constField W ψ) θ t = graphTest θ (φ,ψ) := rfl

end Constant

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} {θ : Ioc (0:ℝ) 1}

section Sizes

variable (hc : CommonChart D W Λ K ε M η) (t : W.J) (u v : Graph θ)
include hc

theorem CommonChart.hessSize_le : D.hessSize t u ≤ graphSize D W Λ * ‖u‖ₑ := by
  have h := (graph_equivalence (hc.leaf_slice t) u).1
  rw [ofReal_norm] at h
  exact (le_self_add.trans le_self_add).trans h

theorem CommonChart.hessAt_measurable : AEStronglyMeasurable (D.hessAt t u) volume := by
  have hf : Continuous fun x : Space => fun i => D.legAt i ((t:ℝ),x) :=
    continuous_pi fun i => ((D.legAt_smooth i).continuousOn.mono
      (prod_mono W.sub Subset.rfl)).comp_continuous (by fun_prop) fun x => ⟨t.2,mem_univ x⟩
  exact Restart.Completed.frameArr_measurable hf
    (Restart.Completed.leafHessian_mem (hc.leaf_slice t) u).1

theorem CommonChart.hessSize_triangle : D.hessSize t u ≤ D.hessSize t v + D.hessSize t (u - v) := by
  have ht := W.sub t.2
  rw [Framed.hessSize_eq ht,Framed.hessSize_eq ht,Framed.hessSize_eq ht]
  have h : D.hessAt t u =ᵐ[leafVolume (D.leaf t)] D.hessAt t v + D.hessAt t (u - v) := by
    refine leafVolume_ac.ae_le ?_
    filter_upwards [Framed.hessAt_sub (D := D.toFramed) (t:ℝ) u v] with x hx
    rw [Pi.add_apply,hx,add_sub_cancel]
  rw [eLpNorm_congr_ae h]
  exact eLpNorm_add_le ((hc.hessAt_measurable t v).mono_ac leafVolume_ac)
    ((hc.hessAt_measurable t _).mono_ac leafVolume_ac) (by norm_num)

omit hc in
theorem second_triangle : D.secondSize t u ≤ D.secondSize t v + D.secondSize t (u - v) := by
  have h : D.secondAt t u =ᵐ[leafVolume (D.leaf t)] D.secondAt t v + D.secondAt t (u - v) := by
    refine leafVolume_ac.ae_le ?_
    filter_upwards [Framed.secondAt_sub (D := D.toFramed) (t:ℝ) u v] with x hx
    rw [Pi.add_apply,hx,add_sub_cancel]
  rw [Framed.secondSize,eLpNorm_congr_ae h]
  exact eLpNorm_add_le ((Framed.secondAt_measurable t.2 v).mono_ac leafVolume_ac)
    ((Framed.secondAt_measurable t.2 _).mono_ac leafVolume_ac) (by norm_num)

theorem CommonChart.compare_test (z : Test ℂ × Test ℂ) :
    2⁻¹ * D.hessSize t (graphTest θ z) ≤ D.secondSize t (graphTest θ z) ∧
      D.secondSize t (graphTest θ z) ≤ 2 * D.hessSize t (graphTest θ z) := by
  have h := constField W z.1
  have k := (hc.energy h.tests).2.2.1 t
  rw [secondNorm_path (θ := θ) h (constField W z.2) t,
    hessNorm_graph (θ := θ) h (constField W z.2) t] at k
  exact k

end Sizes

section Compare

theorem enorm_null {X ι : Type*} [NormedAddCommGroup X] {l : Filter ι} {v : ι → X} {u : X}
    (h : Tendsto v l (𝓝 u)) : Tendsto (fun k => ‖v k - u‖ₑ) l (𝓝 0) := by
  have h₀ := (h.sub_const u).enorm
  rw [sub_self] at h₀
  exact h₀.trans_eq (congrArg 𝓝 enorm_zero)

theorem secondOf_tendsto {D : Framed S} (z : ℝ × Space) {P : ℕ → Gradient 3 ℂ} {P₀ : Gradient 3 ℂ}
    {H : ℕ → Gradient 3 (Gradient 3 ℂ)} {H₀ : Gradient 3 (Gradient 3 ℂ)}
    (h : Tendsto (fun k => (P k,H k)) atTop (𝓝 (P₀,H₀))) :
    Tendsto (fun k => D.secondOf z (P k) (H k)) atTop (𝓝 (D.secondOf z P₀ H₀)) := by
  have h₁ := ((Framed.secondOf_continuous (D := D) z).tendsto (P₀,H₀)).comp h
  exact h₁

/-- A sequence of test elements converging in `E_*` with converging arrays almost everywhere. -/
theorem test_sequence (u : Graph θ) : ∃ z : ℕ → Test ℂ × Test ℂ,
    Tendsto (fun k => graphTest θ (z k)) atTop (𝓝 u) ∧ ∀ᵐ x : Space,
      Tendsto (fun k => ((Graph.position (graphTest θ (z k))).gradient x,
        Graph.hessian (graphTest θ (z k)) x)) atTop
          (𝓝 ((Graph.position u).gradient x,Graph.hessian u x)) := by
  obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp (graph_dense θ u)
  choose z hz using hv
  have h₁ : Tendsto (fun k => gradientL (Graph.position (v k))) atTop
      (𝓝 (gradientL (Graph.position u))) :=
    ((gradientL.continuous.comp Graph.position.continuous).tendsto u).comp hl
  have h₂ : Tendsto (fun k => Graph.hessian (v k)) atTop (𝓝 (Graph.hessian u)) :=
    (Graph.hessian.continuous.tendsto u).comp hl
  obtain ⟨m,hm,k₁⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨n,hn,k₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    (h₂.comp hm.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun k => z (m (n k)),?_,?_⟩
  · simp only [hz]
    exact hl.comp (hm.tendsto_atTop.comp hn.tendsto_atTop)
  · simp only [hz]
    filter_upwards [k₁,k₂] with x a₁ a₂
    exact (a₁.comp hn.tendsto_atTop).prodMk_nhds a₂

variable (hc : CommonChart D W Λ K ε M η) (t : W.J)
include hc

theorem CommonChart.hessSize_tendsto {ι : Type*} {l : Filter ι} {v : ι → Graph θ} {u : Graph θ}
    (h : Tendsto v l (𝓝 u)) : Tendsto (fun k => D.hessSize t (v k - u)) l (𝓝 0) := by
  exact null_of_le (null_mul (c := graphSize D W Λ) ENNReal.ofReal_ne_top (enorm_null h))
    fun k => hc.hessSize_le t _

omit hc in
/-- The array of the limit is bounded by the arrays of the sequence. -/
theorem second_fatou {u : Graph θ} {z : ℕ → Test ℂ × Test ℂ} (ha : ∀ᵐ x : Space,
      Tendsto (fun k => ((Graph.position (graphTest θ (z k))).gradient x,
        Graph.hessian (graphTest θ (z k)) x)) atTop
          (𝓝 ((Graph.position u).gradient x,Graph.hessian u x))) :
    D.secondSize t u ≤ atTop.liminf fun k => D.secondSize t (graphTest θ (z k)) := by
  have h₁ : ∀ᵐ x ∂leafVolume (D.leaf t), Tendsto (fun k => D.secondAt t (graphTest θ (z k)) x) atTop
      (𝓝 (D.secondAt t u x)) := by
    refine leafVolume_ac.ae_le ?_
    filter_upwards [ha] with x hx
    unfold Framed.secondAt
    exact secondOf_tendsto _ hx
  exact Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k =>
    (Framed.secondAt_measurable (D := D.toFramed) t.2 (graphTest θ (z k))).mono_ac
      leafVolume_ac) _ h₁

/-- The upper bound for the array of second frame derivatives. -/
theorem CommonChart.second_le (u : Graph θ) : D.secondSize t u ≤ 2 * D.hessSize t u := by
  obtain ⟨z,hz,ha⟩ := test_sequence u
  have h₁ := second_fatou (D := D) t ha
  have h₂ : Tendsto (fun k => 2 * (D.hessSize t u + D.hessSize t (graphTest θ (z k) - u))) atTop
      (𝓝 (2 * D.hessSize t u)) := by
    have h := ENNReal.Tendsto.const_mul (a := 2)
      ((tendsto_const_nhds (x := D.hessSize t u)).add (hc.hessSize_tendsto t hz))
      (.inr ENNReal.ofNat_ne_top)
    rwa [add_zero] at h
  refine h₁.trans ((liminf_le_liminf (.of_forall fun k => ?_)).trans h₂.liminf_eq.le)
  exact (hc.compare_test t (z k)).2.trans (mul_le_mul_right (hc.hessSize_triangle t _ u) 2)

/-- Both bounds of the array of second frame derivatives by the covariant Hessian, at every time. -/
theorem CommonChart.second_compare (u : Graph θ) : 2⁻¹ * D.hessSize t u ≤ D.secondSize t u ∧
    D.secondSize t u ≤ 2 * D.hessSize t u := by
  refine ⟨?_,hc.second_le t u⟩
  obtain ⟨z,hz,-⟩ := test_sequence u
  have h₀ := hc.hessSize_tendsto t hz
  have h₁ : Tendsto (fun k => D.secondSize t u + 3 * D.hessSize t (graphTest θ (z k) - u)) atTop
      (𝓝 (D.secondSize t u)) := by
    have h := (tendsto_const_nhds (x := D.secondSize t u)).add
      (ENNReal.Tendsto.const_mul (a := 3) h₀ (.inr ENNReal.ofNat_ne_top))
    rwa [mul_zero,add_zero] at h
  refine ge_of_tendsto' h₁ fun k => ?_
  have hs : D.hessSize t (u - graphTest θ (z k)) = D.hessSize t (graphTest θ (z k) - u) := by
    have h : D.hessAt t (u - graphTest θ (z k)) =ᵐ[leafVolume (D.leaf t)]
        -D.hessAt t (graphTest θ (z k) - u) := by
      refine leafVolume_ac.ae_le ?_
      filter_upwards [Framed.hessAt_sub (D := D.toFramed) (t:ℝ) u (graphTest θ (z k)),
        Framed.hessAt_sub (D := D.toFramed) (t:ℝ) (graphTest θ (z k)) u] with x hx hy
      rw [Pi.neg_apply,hx,hy,neg_sub]
    rw [Framed.hessSize_eq (W.sub t.2),Framed.hessSize_eq (W.sub t.2),eLpNorm_congr_ae h,
      eLpNorm_neg]
  set d := D.hessSize t (graphTest θ (z k) - u)
  have k₁ : D.hessSize t u ≤ D.hessSize t (graphTest θ (z k)) + d :=
    (hc.hessSize_triangle t u (graphTest θ (z k))).trans_eq (by rw [hs])
  have k₂ : 2⁻¹ * D.hessSize t (graphTest θ (z k)) ≤ D.secondSize t u + 2 * d :=
    (hc.compare_test t (z k)).1.trans ((second_triangle t _ u).trans
      (add_le_add_right (hc.second_le t _) _))
  calc 2⁻¹ * D.hessSize t u ≤ 2⁻¹ * (D.hessSize t (graphTest θ (z k)) + d) := by gcongr
    _ = 2⁻¹ * D.hessSize t (graphTest θ (z k)) + 2⁻¹ * d := mul_add _ _ _
    _ ≤ D.secondSize t u + 2 * d + 1 * d := by
      gcongr
      exact ENNReal.inv_le_one.mpr one_le_two
    _ = D.secondSize t u + 3 * d := by ring

end Compare
end Curvature.ProductSlab
