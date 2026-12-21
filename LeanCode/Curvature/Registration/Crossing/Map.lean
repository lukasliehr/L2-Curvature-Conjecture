import Curvature.Registration.Crossing.Map.Basic

/-!
# Matching the actual cut and transporting the lower metric

For step 4 of `sc:registration:crossing-cap`, differentiate the
comparison in coordinates through the common inverse. Its differential
is onto, so testing on these vectors determines the physical derivative
and the entire metric. The isometry holds in a neighbourhood at each
strictly lower point, as required by normal-segment identification.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing

open Einstein (X spacetime)
open Temporal (Model)

local notation "P" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {t : M → ℝ} {Y : M → X} {G : X → Chart.Form X} {U₁ V : Set X}
    {b T Cb δ : ℝ} {R : ℝ → ℝ} {ψ : Model → M} {ψb : Harmonic.X → M}
    {W : Set M} {e : OpenPartialHomeomorph M Model} {D : Gauge.Map}
    {p : M} {y : X} {z : Model}
    (h : CommonInverse I t Y U₁ b T R ψ ψb W e)
    (hD : Gauge.Comparison (O e) b (R b) (g₁ I g e) (g₂ Y G e) Cb D δ)

include h hD

theorem Z_deriv (hy : y ∈ D.source) (u : X) :
    mvfderiv I (Z t Y e D) (Jm e y) (mfderiv P I (Jm e) y u) =
      fderiv ℝ (Θ Y e) (D y) (fderiv ℝ D y u) := by
  have hm := hD.source hy
  have hi := hD.target (D.map_source hy)
  have he : Z t Y e D ∘ Jm e =ᶠ[𝓝 y] Θ Y e ∘ D :=
    ((open_O e).eventually_mem hm).mono fun _ hz => Z_coordinates h D hz
  have hj := ((Jm_smooth h).contMDiffAt ((open_O e).mem_nhds hm)).mdifferentiableAt (by simp)
  have hz := ((Z_smooth h hD).contMDiffAt ((Zdomain_open e D).mem_nhds (Z_mem_Jm hD hy)))
    |>.mdifferentiableAt (by simp)
  have hd := (hD.smooth.contDiffAt (D.open_source.mem_nhds hy)).differentiableAt (by simp)
  have ht := ((Θ_smooth h).contDiffAt ((open_O e).mem_nhds hi)).differentiableAt (by simp)
  have hh := mfderiv_comp y hz hj
  rw [mfderiv_eq_fderiv,he.fderiv_eq (𝕜 := ℝ),fderiv_comp _ ht hd] at hh
  exact DFunLike.congr_fun hh.symm u

theorem Z_eq_Jm (hy : y ∈ Gauge.cap b (R b)) :
    Z t Y e D (Jm e y) = Y (Jm e y) ∧
      mvfderiv I (Z t Y e D) (Jm e y) = mvfderiv I Y (Jm e y) := by
  have hm := hD.contains hy
  have ho := hD.source hm
  constructor
  · rw [Z_coordinates h D ho,hD.fixes _ hy]
    rfl
  · apply ContinuousLinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := (Jm_invertible h ho).surjective w
    rw [Z_deriv h hD hm,hD.fixes _ hy,hD.differential _ hy,
      ContinuousLinearMap.id_apply,Θ_deriv h ho]

theorem Z_eq (hz : spacetime z ∈ Gauge.cap b (R b)) :
    Z t Y e D (e.symm z) = Y (e.symm z) ∧
      mvfderiv I (Z t Y e D) (e.symm z) = mvfderiv I Y (e.symm z) := by
  have he := Z_eq_Jm h hD hz
  rwa [Jm_spacetime] at he

theorem Z_cap {x : Harmonic.X} (hx : x ∈ closedBall 0 (R b)) :
    ψb x ∈ Zdomain e D ∧ Z t Y e D (ψb x) = Y (ψb x) ∧
      mvfderiv I (Z t Y e D) (ψb x) = mvfderiv I Y (ψb x) := by
  refine ⟨Z_cap_mem h hD hx,?_⟩
  rw [← (h.cap x hx).2]
  exact Z_eq h hD (Gauge.cap_point.mpr hx)

variable [FiniteDimensional ℝ E] (hg : SmoothMetric I g)
    (hG : Chart.IsMetricOn G V) (hU : U₁ ⊆ V)

include hg hG hU

theorem Z_metric_Jm (hy : y ∈ Gauge.cone b (R b) Cb δ) (u v : TangentSpace I (Jm e y)) :
    g (Jm e y) u v = G (Z t Y e D (Jm e y))
      (mvfderiv I (Z t Y e D) (Jm e y) u) (mvfderiv I (Z t Y e D) (Jm e y) v) := by
  have hm := hD.domain hy
  have ho := hD.source hm
  have ht : Θ Y e (D y) ∈ V := hU (h.past _ (Jm_mem (hD.target (D.map_source hm)))).1
  obtain ⟨u,rfl⟩ := (Jm_invertible h ho).surjective u
  obtain ⟨v,rfl⟩ := (Jm_invertible h ho).surjective v
  rw [← metric₁ hg e y,hD.pullback y hy,metric₂ hG ht,Z_coordinates h D ho,
    Z_deriv h hD hm,Z_deriv h hD hm]

theorem Z_metric (hz : spacetime z ∈ Gauge.cone b (R b) Cb δ)
    (u v : TangentSpace I (e.symm z)) :
    g (e.symm z) u v = G (Z t Y e D (e.symm z))
      (mvfderiv I (Z t Y e D) (e.symm z) u) (mvfderiv I (Z t Y e D) (e.symm z) v) := by
  have H := Z_metric_Jm h hD hg hG hU hz
  rw [Jm_spacetime] at H
  exact H u v

theorem Z_isometry_on (hp : p ∈ e.source) (hc : spacetime (e p) ∈ Gauge.cone b (R b) Cb δ)
    (ht : (e p).1 < b) : Identification.IsometryAt I g G U₁ (Z t Y e D) p := by
  refine ⟨(Z_image_on h hD (show p ∈ Zdomain e D from ⟨hp,hD.domain hc⟩)).1,?_⟩
  have hs : ContinuousAt (spacetime ∘ e) p := spacetime.continuous.continuousAt.comp
    (e.continuousAt hp)
  filter_upwards [e.open_source.mem_nhds hp,hs.preimage_mem_nhds (cone_near hc ht)] with q hq hq'
  have H := Z_metric h hD hg hG hU (show spacetime (e q) ∈ Gauge.cone b (R b) Cb δ from hq')
  rwa [e.left_inv hq] at H

theorem Z_isometry (hz : spacetime z ∈ Gauge.cone b (R b) Cb δ) (ht : z.1 < b) :
    Identification.IsometryAt I g G U₁ (Z t Y e D) (e.symm z) := by
  have hh := Z_target hD (hD.domain hz)
  apply Z_isometry_on h hD hg hG hU (e.map_target hh)
  · rwa [e.right_inv hh]
  · rwa [e.right_inv hh]

end Curvature.Registration.Crossing
