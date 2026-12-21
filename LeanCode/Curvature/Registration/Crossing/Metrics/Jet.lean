import Curvature.Registration.Crossing.Metrics.Basic

/-!
# First jets at the closed cap

The lift and the common inverse agree upstairs on an open layer.
Strict expansion puts every vertical column at the rim in this
layer immediately after the cut. Pass the metric and its differential
to the cap by continuity.

See `sc:registration:crossing-cap`.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing

open Einstein (X metric spacetime jet regular)
open Sobolev (axis)
open Temporal (Model)

local notation "A" => 𝓘(ℝ,Model)
local notation "P" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {t : M → ℝ} {Y : M → X} {G : X → Chart.Form X} {V U₁ : Set X}
    {b T : ℝ} {R : ℝ → ℝ} {ψ : Model → M} {ψb : Harmonic.X → M}
    {W : Set M} {e : OpenPartialHomeomorph M Model} {y : X}

private theorem cap_jets {m n : Gauge.Field} {D U : Set X}
    (ho : IsOpen D) (hm : ContDiffOn ℝ ∞ m D) (hn : ContDiffOn ℝ ∞ n D)
    (hu : IsOpen U) (he : EqOn m n U) (hy : y ∈ D) (hc : y ∈ closure U) :
    m y = n y ∧ jet m y = jet n y := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hv := ho.mem_nhds hy
  have he' : m =ᶠ[𝓝[U] y] n := he.eventuallyEq_of_mem self_mem_nhdsWithin
  have hd : fderiv ℝ m =ᶠ[𝓝[U] y] fderiv ℝ n := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (he.eventuallyEq_of_mem (hu.mem_nhds hz)).fderiv_eq
  have H := (hm.continuousOn.continuousAt hv).continuousWithinAt (s := U)
  have H' := (hn.continuousOn.continuousAt hv).continuousWithinAt (s := U)
  have K := ((hm.fderiv_of_isOpen ho (m := ∞) (by simp)).continuousOn.continuousAt hv)
    |>.continuousWithinAt (s := U)
  have K' := ((hn.fderiv_of_isOpen ho (m := ∞) (by simp)).continuousOn.continuousAt hv)
    |>.continuousWithinAt (s := U)
  exact ⟨tendsto_nhds_unique (H.tendsto.congr' he') H'.tendsto,
    funext fun i => DFunLike.congr_fun (tendsto_nhds_unique (K.tendsto.congr' hd) K'.tendsto) (axis i)⟩

variable [FiniteDimensional ℝ E]
    (h : CommonInverse I t Y U₁ b T R ψ ψb W e)
    (hg : SmoothMetric I g) (hG : Chart.IsMetricOn G V) (hV : U₁ ⊆ V)

include h hg hG hV

theorem metric_eq (hy : y ∈ O e)
    (hi : ∀ v w, g (Jm e y) v w = G (Y (Jm e y)) (mvfderiv I Y (Jm e y) v)
      (mvfderiv I Y (Jm e y) w)) :
    g₁ I g e y = g₂ Y G e y := by
  have hm : Θ Y e y ∈ V := hV (h.past _ (Jm_mem hy)).1
  apply Subtype.ext
  ext i j
  rw [← Einstein.metric_axis,← Einstein.metric_axis,metric₁ hg,metric₂ hG hm,
    Θ_deriv h hy,Θ_deriv h hy]
  exact hi _ _

theorem metric_layer (hR : Continuous R) (hmono : StrictMono R)
    (hi : ∀ z ∈ graphDomain b T R, ∀ v w, g (ψ z) v w =
      G (Y (ψ z)) (mvfderiv I Y (ψ z) v) (mvfderiv I Y (ψ z) w)) :
    ∃ U : Set X, IsOpen U ∧ EqOn (g₁ I g e) (g₂ Y G e) U ∧ Gauge.cap b (R b) ⊆ closure U := by
  obtain ⟨ε,hε,hT,hupper⟩ := h.upper
  let D := {z : Model | z.1 ∈ Ioo b (b+ε) ∧ ‖z.2‖ < R z.1}
  have ho : IsOpen D := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.norm (hR.comp continuous_fst))
  refine ⟨spacetime.symm ⁻¹' D,ho.preimage spacetime.symm.continuous,?_,?_⟩
  · intro y hy
    obtain ⟨hu,he⟩ := hupper (spacetime.symm y) hy.1 hy.2
    have hm : spacetime.symm y ∈ graphDomain b T R :=
      ⟨⟨hy.1.1,(hy.1.2.trans hT).le⟩,hy.2⟩
    apply metric_eq h hg hG hV hu
    have ht : Jm e y = ψ (spacetime.symm y) := he
    rw [ht]
    exact hi _ hm
  · intro y hy
    let f := fun t => spacetime (t,Einstein.spacePart y)
    have hc : Continuous f := spacetime.continuous.comp (continuous_id.prodMk continuous_const)
    have hb : b ∈ closure (Ioo b (b+ε)) := by
      rw [closure_Ioo (lt_add_of_pos_right _ hε).ne]
      exact left_mem_Icc.mpr (le_add_of_nonneg_right hε.le)
    have hm : MapsTo f (Ioo b (b+ε)) (spacetime.symm ⁻¹' D) := by
      intro t ht
      unfold f
      rw [Set.mem_preimage,ContinuousLinearEquiv.symm_apply_apply]
      exact ⟨ht,hy.2.trans_lt (hmono ht.1)⟩
    have he : f b = y := by
      unfold f
      rw [← hy.1,Einstein.spacetime_apply,Einstein.point_spacePart]
    exact he ▸ hm.closure hc hb

theorem metrics_cap (hR : Continuous R) (hmono : StrictMono R)
    (hi : ∀ z ∈ graphDomain b T R, ∀ v w, g (ψ z) v w =
      G (Y (ψ z)) (mvfderiv I Y (ψ z) v) (mvfderiv I Y (ψ z) w))
    (h₁ : MetricData (O e) (g₁ I g e)) (h₂ : MetricData (O e) (g₂ Y G e)) :
    EqOn (g₁ I g e) (g₂ Y G e) (Gauge.cap b (R b)) ∧
    EqOn (jet (g₁ I g e)) (jet (g₂ Y G e)) (Gauge.cap b (R b)) := by
  obtain ⟨U,hu,he,hc⟩ := metric_layer h hg hG hV hR hmono hi
  have H (z) (hz : z ∈ Gauge.cap b (R b)) :=
    cap_jets (open_O e) h₁.smooth h₂.smooth hu he (h.cap_image hz) (hc hz)
  exact ⟨fun z hz => (H z hz).1,fun z hz => (H z hz).2⟩

end Curvature.Registration.Crossing
