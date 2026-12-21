import Curvature.Harmonic.SmallBalls.Geometry
import Curvature.Harmonic.SmallBalls.Norms

/-!
# Small rescaled harmonic data at every centre

Lemma `st:nonlinear:all-centers:small-balls`. Use a single physical
chart at each centre and rescale it by the requested radius. All
constants are fixed by the numerical parameters. The argument works
for any smooth covariant two-tensor satisfying the displayed norm bound.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.SmallBalls

open LimitNotation
open Buffered (nabla)
open ExteriorChart (hnorm)
open Sobolev.Ball (region)
open MetricChange (ballPower)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} {p : M} {r P v δ L : ℝ}

/-- The harmonicity, both ordered weak Sobolev bounds, quadratic
comparison and all ball inclusions refer to the same chart. -/
structure SmallChart (hg : IsRiemannian I g) (k : BilinearField I M)
    (p : M) (hr : 0 < r) (δ L : ℝ) (χ : OpenPartialHomeomorph M X) : Prop where
  chart : χ ∈ maximalAtlas I ∞ M
  center : p ∈ χ.source
  origin : χ p = 0
  target : Metric.closedBall (0:X) L ⊆ χ.target
  harmonic : ∀ i : Fin 3, ∀ x ∈ χ.source,
    laplacian (rescaled_metric hg hr) (fun z => χ z i) x = 0
  size : hnorm (region 0 L) 2 (metricMatrix χ ((r^2)⁻¹ • g) - 1) +
    hnorm (region 0 L) 1 (metricMatrix χ (r⁻¹ • k)) ≤ ENNReal.ofReal δ
  comparison : ∀ x ∈ ball (0:X) L, ∀ w : X,
    (1-δ) * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ metricMatrix χ ((r^2)⁻¹ • g) x *ᵥ w.ofLp ∧
    w.ofLp ⬝ᵥ metricMatrix χ ((r^2)⁻¹ • g) x *ᵥ w.ofLp ≤ (1+δ) * ‖w‖ ^ 2
  balls : ∀ a ∈ Ioc (0:ℝ) (L/2),
    hg.spatialBall p (a*r/2) ⊆ χ.source ∩ χ ⁻¹' ball 0 a ∧
    χ.source ∩ χ ⁻¹' ball 0 a ⊆ hg.spatialBall p (2*a*r)

theorem unit_interior (hL : 4 ≤ L) : Metric.closedBall (0:X) 1 ⊆ ball 0 L :=
  closedBall_subset_ball (by linarith)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem small_balls (hP : 0 ≤ P) (hv : 0 < v) (hδ : 0 < δ) (hL : 4 ≤ L)
    (hg : IsRiemannian I g) (hk : Atlas.SmoothEntries Initial.basis k) (hc : hg.LengthComplete)
    (hvol : ENNReal.ofReal v ≤ volumeRadius hg 1)
    (hsize : ricciSize hg univ +
      eLpNorm (fun z => hg.tensorNorm (nabla hg k z)) 2 (volumeMeasure hg) +
      eLpNorm (fun z => hg.tensorNorm (Tensor.ofFormField k z)) 4 (volumeMeasure hg) ^ 2 ≤
        ENNReal.ofReal P)
    (p : M) (hr : 0 < r) (hu : r ≤ radius P hv hδ L) :
    ∃ χ, SmallChart hg k p hr δ L χ := by
  let ε := tolerance δ L
  let ρ := physicalRadius P hv (tolerance_mem hδ L)
  have he : 0 < ε := (tolerance_mem hδ L).1
  have hρ : 0 < ρ := physicalRadius_pos _ _ _
  have hL' : 0 < L := by linarith
  obtain ⟨hb, ha, hh⟩ := threshold_bounds hδ hL' (A_nonneg he hρ hP L) (H_nonneg P L) hr hu
  obtain ⟨⟨χ,hχ⟩,hK⟩ := physical_chart hg hP hv (tolerance_mem hδ L) hc hvol
    (le_self_add.trans (le_self_add.trans hsize)) p
  have hk₀ : eLpNorm (fun z => hg.tensorNorm (Tensor.ofFormField k z)) 4 (volumeMeasure hg) ≤
      ENNReal.ofReal (√P) := by
    apply Weighted.le_of_sq_eNorm
    rw [← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt hP]
    exact le_add_self.trans hsize
  obtain ⟨_,_,h₁,_,h₂,h₃⟩ := Buffered.chart_bounds hχ hK hk hP hk₀
    (le_add_self.trans (le_self_add.trans hsize))
  let ψ := rescaledChart χ hr
  have hψ : IsHarmonicChart (rescaled_metric hg hr) p (ρ/r) ε ψ := by
    rw [div_eq_inv_mul]
    exact hχ.rescaled hr
  have hK' : IsCompact (Harmonic.closedBall (rescaled_metric hg hr) p (ρ/r)) := by
    rw [closedBall_scale hg hr, mul_div_cancel₀ _ hr.ne']
    exact hK
  have hR : 2*L ≤ ρ/r/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_div_iff₀ hr]
    linarith
  have ht := (closedBall_subset_closedBall (by linarith : L ≤ ρ/r/2)).trans
    (Buffered.half_ball hψ hK')
  have hs : ball (0:X) L ⊆ ψ.target := ball_subset_closedBall.trans ht
  have hclose (y) (hy : y ∈ ball (0:X) L) := Buffered.close hψ hK' (hs hy)
  refine ⟨ψ, hψ.atlas, centered hψ, hψ.centered, ht, hψ.harmonic, ?_, ?_,
    inclusions hr hψ hK' hL' hR⟩
  · have hm : MapsTo (fun z : X => r • z) (ball 0 L) χ.target :=
      fun _ hy => (rescaledChart_target hr χ).le (hs hy)
    have hke : EqOn (metricMatrix ψ (r⁻¹ • k))
        (fun z : X => r • metricMatrix χ k (r • z)) (ball 0 L) :=
      fun _ hy => second_form hr hχ.atlas k (hs hy)
    have hks : ContDiffOn ℝ ∞ (metricMatrix ψ (r⁻¹ • k)) (ball 0 L) :=
      ((contDiffOn_const (c := r)).smul ((Buffered.smooth_k hχ.atlas hk).comp
        (show ContDiffOn ℝ ∞ (fun z : X => r • z) (ball 0 L) by fun_prop) hm)).congr (fun _ hy => hke hy)
    refine (ordered_bound hr he hρ hP hb ((smooth_metricMatrix (rescaled_metric hg hr)
      hψ.atlas).mono hs) hks hclose (fun _ hy => rescaled_metricMatrix hr hχ.atlas g (hs hy))
      hke h₁ h₂ h₃).trans (ENNReal.ofReal_le_ofReal ?_)
    have hl : ballPower L (1/2) * (2 * ε) ≤ δ / 4 := (tolerance_bounds hδ L).2
    linarith
  · intro y hy w
    exact Finish.close_bounds ((hclose _ hy).trans
      ((tolerance_bounds hδ L).1.trans (by linarith))) w

end Curvature.Harmonic.SmallBalls
