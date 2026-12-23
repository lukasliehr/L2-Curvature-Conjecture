import Curvature.Introduction.Development.CoreBalls.Paths
import Curvature.Geometry.VolumeRatio
import Curvature.LeafHessian.Geometry
import Curvature.Strategy.NormalGraph.NormalData

/-!
# Metric and volume in normal labels

Lemma `st:strategyoftheproof:normal-distortion:geometry`. The distortion `D(s)` is the function
`LeafHessian.distortion`. It grows at most at the rate of a bound for `n|k|`. The first variation
of the metric gives the comparison with the initial metric, and the comparison of path lengths
gives the lower bound for the volume radius, since the volume in the labels does not change.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X volumeMeasure)
open LeafHessian (rate distortion)
open NormalLapse (leaf)
open NormalLapse.Product (G n)
open Temporal (Leaf inclusion)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

section Growth

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    (P : NormalLapse.Product (V := X) I g J t F)

theorem distortion_zero : distortion P 0 = 0 := by
  simp [distortion]

theorem distortion_mono : Monotone (distortion P) := fun _ _ hs =>
  iSup_mono fun _ => lintegral_mono_set (Icc_subset_Icc_right hs)

/-- On a window with `n|k| ≤ K` the distortion grows at most at the rate `K`. -/
theorem distortion_step {a b K r s : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hb : ∀ u ∈ Icc a b, ∀ x, rate P u x ≤ K) (hr : a ≤ r) (hs : r ≤ s) (hsb : s ≤ b) :
    distortion P s ≤ distortion P r + ENNReal.ofReal (K * (s - r)) := by
  refine iSup_le fun x => ?_
  have h₁ : ∫⁻ u in Ioc r s, ENNReal.ofReal (rate P u x) ≤ ENNReal.ofReal (K * (s - r)) := by
    calc
      _ ≤ ∫⁻ _ in Ioc r s, ENNReal.ofReal K := setLIntegral_mono' measurableSet_Ioc fun u hu =>
        ENNReal.ofReal_le_ofReal (hb u ⟨hr.trans hu.1.le,hu.2.trans hsb⟩ x)
      _ = _ := by rw [setLIntegral_const,Real.volume_Ioc,ENNReal.ofReal_mul hK]
  rw [← Icc_union_Ioc_eq_Icc (ha.trans hr) hs]
  exact (lintegral_union_le _ _ _).trans (add_le_add
    (le_iSup (fun x => ∫⁻ u in Icc 0 r, ENNReal.ofReal (rate P u x)) x) h₁)

/-- On a window with `n|k| ≤ K` that starts at a finite value, the distortion is finite and its
real representative is `K`-Lipschitz. -/
theorem distortion_window {a b K : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hD : distortion P a < ⊤)
    (hb : ∀ u ∈ Icc a b, ∀ x, rate P u x ≤ K) :
    (∀ s ∈ Icc a b, distortion P s < ⊤) ∧
      LipschitzOnWith K.toNNReal (fun s => (distortion P s).toReal) (Icc a b) := by
  have hf (s : ℝ) (hs : s ∈ Icc a b) : distortion P s < ⊤ :=
    (distortion_step P hK ha hb le_rfl hs.1 hs.2).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hD,ENNReal.ofReal_lt_top⟩)
  have key {r s : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (h : r ≤ s) :
      |(distortion P s).toReal - (distortion P r).toReal| ≤ K * |s - r| := by
    have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hf r hr).ne,ENNReal.ofReal_ne_top⟩)
      (distortion_step P hK ha hb hr.1 h hs.2)
    have h₂ := ENNReal.toReal_mono (hf s hs).ne (distortion_mono P h)
    rw [ENNReal.toReal_add (hf r hr).ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hK (sub_nonneg.mpr h))] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr h₂),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  refine ⟨hf,LipschitzOnWith.of_dist_le_mul fun r hr s hs => ?_⟩
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal K hK]
  rcases le_total r s with h | h
  · rw [abs_sub_comm,abs_sub_comm r]
    exact key hr hs h
  · exact key hs hr h

/-- The threshold argument on an initial window: the distortion is at most `d/2` for a short time,
a bound by `d` passes to the end of an interval, and a bound by `d/2` gives the bound `d` for a
further time that depends only on `K` and `d`. -/
theorem distortion_threshold {b K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d)
    (hb : ∀ u ∈ Icc 0 b, ∀ x, rate P u x ≤ K) :
    (∀ s ∈ Icc 0 b, s ≤ d / (2*(K+1)) → distortion P s ≤ ENNReal.ofReal (d/2)) ∧
    (∀ s ∈ Ioc 0 b, (∀ r ∈ Ico 0 s, distortion P r ≤ ENNReal.ofReal d) →
      distortion P s ≤ ENNReal.ofReal d) ∧
    ∀ s ∈ Icc 0 b, distortion P s ≤ ENNReal.ofReal (d/2) →
      ∀ u, 0 ≤ u → s + u ≤ b → u ≤ d / (2*(K+1)) → distortion P (s+u) ≤ ENNReal.ofReal d := by
  have hu {u : ℝ} (h₀ : 0 ≤ u) (h : u ≤ d / (2*(K+1))) : K * u ≤ d/2 := by
    rw [le_div_iff₀ (by linarith)] at h
    nlinarith
  refine ⟨fun s hs h => ?_,fun s hs h => ?_,fun s hs h u h₀ hsb h₁ => ?_⟩
  · have h₁ := distortion_step P hK le_rfl hb le_rfl hs.1 hs.2
    rw [distortion_zero,zero_add,sub_zero] at h₁
    exact h₁.trans (ENNReal.ofReal_le_ofReal (hu hs.1 h))
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨r,hr₀,hrs,hr⟩ : ∃ r, 0 ≤ r ∧ r < s ∧ K * (s-r) ≤ ε := by
      refine ⟨max 0 (s - ε/(K+1)),le_max_left _ _,max_lt hs.1 (sub_lt_self _ (by positivity)),?_⟩
      have h₂ : s - max 0 (s - ε/(K+1)) ≤ ε/(K+1) := by linarith [le_max_right 0 (s - ε/(K+1))]
      have h₃ : 0 ≤ s - max 0 (s - ε/(K+1)) :=
        sub_nonneg.mpr (max_le hs.1.le (sub_le_self _ (by positivity)))
      rw [le_div_iff₀ (by linarith)] at h₂
      nlinarith
    refine (distortion_step P hK le_rfl hb hr₀ hrs.le hs.2).trans (add_le_add (h r ⟨hr₀,hrs⟩) ?_)
    exact (ENNReal.ofReal_le_ofReal hr).trans_eq (ENNReal.ofReal_coe_nnreal)
  · refine (distortion_step P hK le_rfl hb hs.1 (le_add_of_nonneg_right h₀) hsb).trans ?_
    rw [add_sub_cancel_left]
    refine (add_le_add h (ENNReal.ofReal_le_ofReal (hu h₀ h₁))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),add_halves]

/-- The comparison of the metrics in the labels with the initial metric. -/
theorem metric_comparison {T d s : ℝ} (hJ : J.carrier = Icc 0 T) (hd : 0 ≤ d)
    (hD : distortion P T ≤ ENNReal.ofReal d) (hs : s ∈ Icc 0 T) (x : N) (v : TangentSpace S x) :
    Real.exp (-(2*d)) * G I g F 0 x v v ≤ G I g F s x v v ∧
      G I g F s x v v ≤ Real.exp (2*d) * G I g F 0 x v v := by
  have hm {r : ℝ} (hr : r ∈ Icc 0 T) : r ∈ J.carrier := hJ.symm ▸ hr
  by_cases hv : v = 0
  · rw [hv]
    simp
  refine LeafHessian.exp_comparison (f := fun r => G I g F r x v v)
    (f' := fun r => -2 * n I g t F r x * P.second r x v v) (a := fun r => rate P r x) hs hd
    (fun r hr => hJ ▸ P.metric_evolution (hm hr) x v v)
    (fun r hr => (P.slice_metric (hm hr)).positive x v hv) (fun r hr => ?_)
    ((le_iSup (fun x => ∫⁻ r in Icc 0 s, ENNReal.ofReal (rate P r x)) x).trans
      ((distortion_mono P hs.2).trans hD))
  have h := LeafHessian.rate_bound P (hm hr) x v
  rw [show -2 * n I g t F r x * P.second r x v v = -(2 * (n I g t F r x * P.second r x v v)) by
    ring,abs_neg,abs_mul,abs_of_pos two_pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left h zero_le_two

end Growth

end Curvature.Strategy.NormalGraph
