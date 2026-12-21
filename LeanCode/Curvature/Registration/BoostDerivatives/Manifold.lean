import Curvature.Registration.BoostDerivatives.Chart
import Curvature.Geometry.MetricDefinitions.Core

/-!
# The boost and its derivative on the actual manifolds

Part 6, `st:fd034-2:boost-derivatives`. Use the open representatives
of the two normal fields and of the map near the chosen point. The
metric pullback is used on the source side only.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Boost

open Chart

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J N} {t : M → ℝ} {τ : N → ℝ}
    {U : Set M} {Φ : M → N} {p : M}

def value (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (g : BilinearField I M) (h : BilinearField J N) (t : M → ℝ) (τ : N → ℝ)
    (Φ : M → N) (p : M) : ℝ :=
  -h (Φ p) (mfderiv I J Φ p (normal I g t p)) (normal J h τ (Φ p))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]

theorem surjective (hg : SmoothMetric I g) (hd : finrank ℝ E = finrank ℝ F)
    (hΦ : IsometryOn I J g h U Φ) (hp : p ∈ U) :
    Function.Surjective (mfderiv I J Φ p) := by
  letI := tangent_finite I p
  letI := tangent_finite J (Φ p)
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv I J Φ p).toLinearMap) ((tangent_finrank (I := I) p).trans
      (hd.trans (tangent_finrank (I := J) (Φ p)).symm))).mp
  intro u v huv
  change mfderiv I J Φ p u = mfderiv I J Φ p v at huv
  apply hg.nondegenerate
  ext w
  rw [hΦ.metric _ hp,hΦ.metric _ hp,huv]

omit [FiniteDimensional ℝ E] in
private theorem agrees (hΦ : IsometryOn I J g h U Φ) (hp : p ∈ U)
    {φ : E → F} {D D₁ : Set E} {V D₂ : Set F} {B : F → Form F} {X : E → E} {Y : F → F}
    (R : ChartRepresentative I J Φ p (Φ p) p φ D)
    (A : MetricRepresentative J h (Φ p) (Φ p) B V)
    (C : VectorRepresentative I (normal I g t) p p X D₁)
    (C' : VectorRepresentative J (normal J h τ) (Φ p) (Φ p) Y D₂) :
    value I J g h t τ Φ =ᶠ[𝓝 p] chartValue φ B X Y ∘ extChartAt I p := by
  have ha := continuousAt_extChartAt (I := I) p
  have hb := (continuousAt_extChartAt (I := J) (Φ p)).comp (hΦ.differentiable hp).continuousAt
  filter_upwards [hΦ.openSet.mem_nhds hp,extChartAt_source_mem_nhds (I := I) p,
    ha.preimage_mem_nhds (R.isOpen.mem_nhds R.mem),
    ha.preimage_mem_nhds (C.isOpen.mem_nhds C.mem),
    hb.preimage_mem_nhds (C'.isOpen.mem_nhds C'.mem),
    hb.preimage_mem_nhds (A.metric.isOpen.mem_nhds A.mem)] with z hz hs hd hc hc' hv
  rw [Function.comp_apply,chartValue,C.eval hs hc,R.deriv hs hd (hΦ.differentiable hz),
    R.agrees z hs hd,C'.eval (R.mapsTo z hs hd) hc',A.eval (R.mapsTo z hs hd) hv]
  rfl

theorem derivative (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    (hd : finrank ℝ E = finrank ℝ F)
    (hT : SmoothField I (normal I g t)) (hS : SmoothField J (normal J h τ))
    (hΦ : IsometryOn I J g h U Φ) (hp : p ∈ U) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (value I J g h t τ Φ) p ∧
    ∀ v, mvfderiv I (value I J g h t τ Φ) p v =
      -(h (Φ p) (mfderiv I J Φ p (hg.vectorDerivative (normal I g t) p v))
          (normal J h τ (Φ p)) +
        h (Φ p) (mfderiv I J Φ p (normal I g t p))
          (hh.vectorDerivative (normal J h τ) (Φ p) (mfderiv I J Φ p v))) := by
  obtain ⟨_,A⟩ := hg.representative_spec p
  obtain ⟨_,B⟩ := hh.representative_spec (Φ p)
  obtain ⟨φ,D,R,_,P⟩ := hΦ.pullback hp hd A B
  obtain ⟨X,_,C⟩ := hT p p A.source
  obtain ⟨Y,_,C'⟩ := hS (Φ p) (Φ p) B.source
  have ha : ContMDiffAt I 𝓘(ℝ,E) ∞ (extChartAt I p) p := contMDiffAt_extChartAt
  have hx : extChartAt I p p ∈ (extChartAt I p).target ∩ D := ⟨mem_extChartAt_target p,R.mem⟩
  have hX := C.smooth.contDiffAt (C.isOpen.mem_nhds C.mem)
  have hY : ContDiffAt ℝ ∞ Y (φ (extChartAt I p p)) := by
    rw [R.agrees _ A.source R.mem]
    exact C'.smooth.contDiffAt (C'.isOpen.mem_nhds C'.mem)
  have he := agrees hΦ hp R B C C'
  have hc := (chart_smooth P hx hX hY).contMDiffAt
  refine ⟨(hc.comp p ha).congr_of_eventuallyEq he,fun v => ?_⟩
  have he' := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp _ (hc.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at he'
  have h₁ : chartD I p p (hg.vectorDerivative (normal I g t) p v) =
      fderiv ℝ X (extChartAt I p p) (chartD I p p v) +
        christoffel (hg.representative p) (extChartAt I p p) (chartD I p p v)
          (X (extChartAt I p p)) := by
    rw [SmoothMetric.vectorDerivative,C.vectorDerivativeInChart_apply A.source,
      (chartD_invertible I A.source).self_apply_inverse]
  have h₂ (w) : chartD J (Φ p) (Φ p) (hh.vectorDerivative (normal J h τ) (Φ p) w) =
      fderiv ℝ Y (extChartAt J (Φ p) (Φ p)) (chartD J (Φ p) (Φ p) w) +
        christoffel (hh.representative (Φ p)) (extChartAt J (Φ p) (Φ p))
          (chartD J (Φ p) (Φ p) w) (Y (extChartAt J (Φ p) (Φ p))) := by
    rw [SmoothMetric.vectorDerivative,C'.vectorDerivativeInChart_apply B.source,
      (chartD_invertible J B.source).self_apply_inverse]
  have hdv : mvfderiv I (value I J g h t τ Φ) p v =
      fderiv ℝ (chartValue φ (hh.representative (Φ p)) X Y) (extChartAt I p p)
        (chartD I p p v) := DFunLike.congr_fun he' v
  rw [hdv,chart_derivative P hx hX hY,← h₁,C.eval A.source C.mem,
    R.deriv A.source R.mem (hΦ.differentiable hp),R.deriv A.source R.mem (hΦ.differentiable hp),
    R.deriv A.source R.mem (hΦ.differentiable hp),R.agrees _ A.source R.mem,← h₂,
    C'.eval B.source C'.mem,B.eval B.source B.mem,B.eval B.source B.mem]

theorem smoothAt (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    (hd : finrank ℝ E = finrank ℝ F) (ht : SmoothScalar I t) (hτ : SmoothScalar J τ)
    (htime : ∀ q, clockSquare I g t q < 0) (htime' : ∀ q, clockSquare J h τ q < 0)
    (hΦ : IsometryOn I J g h U Φ) (hp : p ∈ U) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (value I J g h t τ Φ) p :=
  (derivative hg hh hd (hg.smooth_normal ht htime) (hh.smooth_normal hτ htime') hΦ hp).1

end Curvature.Registration.Boost
