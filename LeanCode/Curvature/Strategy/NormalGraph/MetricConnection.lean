import Curvature.Calculus.TimeIntegral
import Curvature.Strategy.NormalGraph.ConnectionArrays

/-!
# The metric gradient from the time derivative of the connection

Part 7, `st:fd039-1:metric-from-connection`. The Christoffel symbols are
integrated in time at fixed points and then normed in space. Compatibility
gives back the metric gradient. The bound holds in extended norms, so an
infinite initial size is allowed.
-/

open Filter Manifold MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X)

local notation "S₃" => 𝓘(ℝ,X)

variable {S Q B t : ℝ} {g : ℝ → BilinearField S₃ X}

private theorem scaled {f h : X → Array₃} {c : ℝ} (hc : 0 ≤ c) (hle : ∀ x, ‖f x‖ ≤ c * ‖h x‖) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal c * eLpNorm h 2 volume := by
  have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ⟨c,hc⟩) (p := 2)
    (Eventually.of_forall fun x => hle x : ∀ᵐ x ∂(volume : Measure X), ‖f x‖₊ ≤ ⟨c,hc⟩ * ‖h x‖₊)
  rwa [ENNReal.ofReal_eq_coe_nnreal hc]

/-- Integration in time of a square integrable rate, with an arbitrary initial size. -/
theorem growth {A A' : ℝ → X → Array₃} (hS : 0 < S)
    (hA : ContinuousOn (Function.uncurry A) (Icc 0 S ×ˢ univ))
    (hA' : ContinuousOn (Function.uncurry A') (Icc 0 S ×ˢ univ))
    (hd : ∀ x, ∀ u ∈ Ioo 0 S, HasDerivAt (fun v => A v x) (A' u x) u) (hB : 0 ≤ B)
    (h : ∀ u ∈ Icc 0 S, eLpNorm (A' u) 2 volume ≤ ENNReal.ofReal B) (ht : t ∈ Icc 0 S) :
    eLpNorm (A t) 2 volume ≤ eLpNorm (A 0) 2 volume + ENNReal.ofReal (B * t) := by
  have h0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hS.le⟩
  have hs {F : ℝ → X → Array₃} (hF : ContinuousOn (Function.uncurry F) (Icc 0 S ×ˢ univ))
      {u : ℝ} (hu : u ∈ Icc 0 S) : Continuous (F u) :=
    continuousOn_univ.mp (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨hu,hx⟩)
  have hi := Calculus.time_integral (D := univ) isOpen_univ hA hA' (fun x _ u hu => hd x u hu)
    (.inl rfl) hB (fun u hu => by
      rw [Measure.restrict_univ]
      have hm : MemLp (A' u) 2 volume :=
        ⟨(hs hA' hu).aestronglyMeasurable,(h u hu).trans_lt ENNReal.ofReal_lt_top⟩
      refine ⟨hm,?_⟩
      rw [← toReal_eLpNorm hm.1]
      exact ENNReal.toReal_le_of_le_ofReal hB (h u hu)) ht h0
  rw [Measure.restrict_univ,sub_zero,abs_of_nonneg ht.1] at hi
  have h₁ : eLpNorm (A t - A 0) 2 volume ≤ ENNReal.ofReal (B * t) := by
    rw [← ofReal_lpNorm hi.1]
    exact ENNReal.ofReal_le_ofReal hi.2
  have h₃ := eLpNorm_add_le (hs hA h0).aestronglyMeasurable
    ((hs hA ht).sub (hs hA h0)).aestronglyMeasurable (μ := volume) (p := 2) (by norm_num)
  rw [show A 0 + (A t - A 0) = A t from add_sub_cancel _ _] at h₃
  exact h₃.trans (add_le_add_right h₁ _)

private theorem linear_curve {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {f : ℝ → V} {f' : V} {u : ℝ}
    (hu : u ∈ Ioo 0 S) (hf : HasDerivWithinAt f f' (Icc 0 S) u) :
    HasDerivAt (fun s => L (f s)) (L f') u :=
  L.hasFDerivAt.comp_hasDerivAt u (hf.hasDerivAt (Icc_mem_nhds hu.1 hu.2))

private theorem linear_family {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {F : ℝ × X → V} {D : Set (ℝ × X)}
    (hF : ContDiffOn ℝ ∞ F D) : ContinuousOn (Function.uncurry fun t x => L (F (t,x))) D :=
  L.continuous.comp_continuousOn hF.continuousOn

/-- Lemma `st:fd039-1:metric-from-connection` in Euclidean arrays and Lebesgue measure. -/
theorem metric_from_connection (hS : 0 < S) (hQ : 1 ≤ Q) (hg : MetricPath S Q g) (hB : 0 ≤ B)
    (h : ∀ t ∈ Icc 0 S,
      eLpNorm (fun x => connArray (gammaRate S g t x)) 2 volume ≤ ENNReal.ofReal B)
    (ht : t ∈ Icc 0 S) :
    eLpNorm (fun x => formArray (metricGradient (g t) x)) 2 volume ≤
      ENNReal.ofReal (3 * Q^2) *
        eLpNorm (fun x => formArray (metricGradient (g 0) x)) 2 volume +
      ENNReal.ofReal (2 * Q * B * t) := by
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have h0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hS.le⟩
  obtain ⟨hΓ,hd⟩ := hg.gamma_smooth hS
  have h₁ : eLpNorm (fun x => connArray (gamma (g 0) x)) 2 volume ≤ ENNReal.ofReal (3/2 * Q) *
      eLpNorm (fun x => formArray (metricGradient (g 0) x)) 2 volume :=
    scaled (by positivity) fun x => gamma_le (hg.metric 0 h0) hQ (hg.comparable 0 h0) x
  have h₂ := growth (A := fun t x => connArray (gamma (g t) x))
    (A' := fun t x => connArray (gammaRate S g t x)) hS
    (linear_family (F := fun z : ℝ × X => gamma (g z.1) z.2) connArray hΓ)
    (linear_family (F := fun z : ℝ × X => gammaRate S g z.1 z.2) connArray hd)
    (fun x u hu => linear_curve connArray hu (hg.gamma_deriv hS ⟨hu.1.le,hu.2.le⟩ x)) hB h ht
  refine (scaled (c := 2*Q) (by positivity) fun x =>
    gradient_le (hg.metric t ht) hQ (hg.comparable t ht) x).trans ?_
  refine (mul_le_mul_right (h₂.trans (add_le_add_left h₁ _)) _).trans_eq ?_
  rw [mul_add,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

end Curvature.Strategy.NormalGraph
