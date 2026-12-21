import Curvature.Registration.Crossing.Metrics.Basic

/-!
# Transport into the common gauge chart

The reference map is only locally invertible. Smoothness and invertibility
of its differential suffice for the pullback and the Ricci identity.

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

theorem MetricData.pullback [FiniteDimensional ℝ E]
    {D : Set X} {K : E → Chart.Form E} {U : Set E} {f : X → E} {m : Gauge.Field}
    (ho : IsOpen D) (hK : Chart.IsMetricOn K U)
    (hf : ContDiffOn ℝ ∞ f D) (hm : MapsTo f D U)
    (hi : ∀ y ∈ D, (fderiv ℝ f y).IsInvertible)
    (he : ∀ y ∈ D, ∀ u v, metric m y u v =
      K (f y) (fderiv ℝ f y u) (fderiv ℝ f y v))
    (hv : ∀ y ∈ D, Chart.ricci K (f y) = 0) : MetricData D m := by
  have hd := hf.fderiv_of_isOpen ho (m := ∞) (by simp)
  have hc : ContDiffOn ℝ ∞ m D := by
    refine Einstein.symmetric_smooth fun i j => ?_
    have h := hK.smooth.comp hf hm
    refine ((h.clm_apply (hd.clm_apply (contDiffOn_const (c := axis i)))).clm_apply
      (hd.clm_apply (contDiffOn_const (c := axis j)))).congr ?_
    intro z hz
    exact (Einstein.metric_axis m z i j).symm.trans (he z hz _ _)
  have hu : MapsTo m D regular := by
    intro z hz
    have hI : (metric m z).IsInvertible := by
      apply Chart.Form.invertible_of_injective
      intro u v huv
      apply (hi z hz).injective
      apply (hK.invertible _ (hm hz)).injective
      apply ContinuousLinearMap.ext
      intro w
      obtain ⟨w,rfl⟩ := (hi z hz).surjective w
      rw [← he z hz,← he z hz,huv]
    have hn := Chart.gram_det_ne_zero hI (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    rw [Einstein.gram_metric] at hn
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  refine ⟨hc,hu,fun z hz => ?_⟩
  obtain ⟨d,_⟩ := hi z hz
  have hp : Chart.MetricPullbackOn f (metric m) K D D U :=
    ⟨Einstein.isMetricOn ho hc hu,hK,hf,ho.uniqueDiffOn,Subset.rfl,hm,
      d.toLinearEquiv.finrank_eq,he⟩
  ext u v
  rw [hp.ricci_map hz,hv _ hz]
  rfl

variable (h : CommonInverse I t Y U₁ b T R ψ ψb W e)

include h

theorem reference_data (hG : Chart.IsMetricOn G V) (hV : U₁ ⊆ V)
    (hVac : ∀ y ∈ V, y 0 < 0 → Chart.ricci G y = 0) :
    MetricData (O e) (g₂ Y G e) := by
  have hm : MapsTo (Θ Y e) (O e) V :=
    fun _ hy => hV (h.past _ (Jm_mem hy)).1
  exact MetricData.pullback (open_O e) hG (Θ_smooth h) hm
    (fun _ hy => Θ_invertible h hy) (fun _ hy => metric₂ hG (hm hy))
    (fun _ hy => hVac _ (hm hy) (h.past _ (Jm_mem hy)).2)

end Curvature.Registration.Crossing
