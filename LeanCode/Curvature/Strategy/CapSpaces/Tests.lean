import Curvature.Sobolev.Homogeneous.Core
import Curvature.Strategy.CapSpaces.Spaces

/-!
# Compact smooth pairs in the cap spaces

Part 7, for `st:fd039-1:cap-spaces` and `st:fd039-1:real-cap`. Smooth functions of compact support
have finite sizes for every smooth Riemannian metric, since the density and the lengths are bounded
on compact sets. A real linear map of the values sends test pairs to test pairs.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Strategy.CapSpaces

open Chart (Form christoffel gram)
open Sobolev (Domain axis HasWeakDeriv)
open Sobolev.Homogeneous (Test)
open Restart.Completed

local notation "X" => Domain 3

variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] {G : LeafMetric} {v : X → 𝕜}

section Bounds

instance LeafMetric.locally_finite (G : LeafMetric) : IsLocallyFiniteMeasure G.measure := by
  have hc : Continuous fun x => density (G.form x) := by
    have h : Continuous fun x => gram (G.form x) (axes 3) := by
      refine continuous_matrix fun i j => ?_
      simp only [Chart.gram_apply]
      exact (G.smooth.continuous.clm_apply continuous_const).clm_apply continuous_const
    exact h.matrix_det.abs.sqrt
  exact IsLocallyFiniteMeasure.withDensity_ofReal hc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The length of a tensor of rank two is at most a multiple of its norm. -/
theorem length₂_le (B : Form X) (A : X →L[ℝ] X →L[ℝ] E) :
    length₂ B A ≤ (∑ i, ∑ j, |inv B i j|) * ‖A‖ := by
  set c := ∑ i, ∑ j, |inv B i j|
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA (a : Fin 3) : ‖A (axis a)‖ ≤ ‖A‖ := by
    simpa only [norm_axis,mul_one] using A.le_opNorm (axis a)
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hc (norm_nonneg A),?_⟩
  have h (a b : Fin 3) : inv B a b * pair B (A (axis a)) (A (axis b)) ≤
      |inv B a b| * (c * (‖A‖ * ‖A‖)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((pair_le B _ _).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hA a) (hA b) (norm_nonneg _) (norm_nonneg A)) hc
  calc pair₂ B A A ≤ ∑ a, ∑ b, |inv B a b| * (c * (‖A‖ * ‖A‖)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = c * (c * (‖A‖ * ‖A‖)) := by simp only [← Finset.sum_mul]; rfl
    _ = (c * ‖A‖) ^ 2 := by ring

theorem inverse_sum_continuous (G : LeafMetric) :
    Continuous fun x => ∑ i, ∑ j, |inv (G.form x) i j| :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (G.inv_continuous i j).abs

theorem compact_bound {V : Type*} [NormedAddCommGroup V] {f : X → V} {c l : X → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) (hc : Continuous c)
    (hl : ∀ x, ‖l x‖ ≤ c x * ‖f x‖) (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    eLpNorm l 2 μ < ⊤ := by
  have h : MemLp (fun x => c x * ‖f x‖) 2 μ :=
    (hc.mul hf.norm).memLp_of_hasCompactSupport hs.norm.mul_left
  exact (eLpNorm_mono fun x => (hl x).trans (le_abs_self _)).trans_lt h.2

theorem size₁_compact {p : X → X →L[ℝ] 𝕜} (hp : Continuous p) (hc : HasCompactSupport p) :
    size₁ G p < ⊤ :=
  compact_bound hp hc (inverse_sum_continuous G).sqrt (fun x => by
    rw [norm_length]
    exact length_le _ _) G.measure

theorem size₂_compact {A : X → X →L[ℝ] X →L[ℝ] 𝕜} (hA : Continuous fun x => arr₂ (A x))
    (hc : HasCompactSupport fun x => arr₂ (A x)) : size₂ G A < ⊤ :=
  compact_bound hA hc (inverse_sum_continuous G) (fun x => by
    rw [norm_length₂]
    exact (length₂_le _ _).trans (mul_le_mul_of_nonneg_left (norm_le_arr₂ (A x))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))) G.measure

end Bounds

section Tests

/-- The classical Hessian `∂_i∂_jv - Γ^a_{ij}∂_av`. -/
def classicalHessian (G : LeafMetric) (v : X → 𝕜) (x : X) : X →L[ℝ] X →L[ℝ] 𝕜 :=
  fderiv ℝ (fderiv ℝ v) x - conn G.form (fderiv ℝ v) x

theorem hasHessian_smooth (hv : ContDiff ℝ ∞ v) :
    HasHessian G (fderiv ℝ v) (classicalHessian G v) := by
  intro i j
  have hd : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  have h := Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume) (Ω := ⊤)
    (f := fun x => fderiv ℝ v x (axis j))
    ((hd.clm_apply contDiff_const).of_le (by simp)).contDiffOn (axis i)
  refine weak_congr h .rfl (.of_forall fun x => ?_)
  have h₂ : HasFDerivAt (fun x => fderiv ℝ v x (axis j))
      ((ContinuousLinearMap.apply ℝ 𝕜 (axis j)).comp (fderiv ℝ (fderiv ℝ v) x)) x :=
    (ContinuousLinearMap.apply ℝ 𝕜 (axis j : X)).hasFDerivAt.comp x
      ((hd.differentiable (by simp)) x).hasFDerivAt
  simp only [h₂.fderiv]
  exact (sub_add_cancel (fderiv ℝ (fderiv ℝ v) x (axis i) (axis j))
    (fderiv ℝ v x (christoffel G.form x (axis i) (axis j)))).symm

theorem isFirst_test (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) : IsFirst G v where
  six := hv.continuous.memLp_of_hasCompactSupport hc
  weak := ⟨_,.of_smooth hv⟩
  square := by
    rw [size₁_congr (HasDifferential.of_smooth hv).eq]
    exact size₁_compact (hv.continuous_fderiv (by simp)) (hc.fderiv ℝ)

theorem classicalHessian_continuous (hv : ContDiff ℝ ∞ v) :
    Continuous fun x => arr₂ (classicalHessian G v x) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
  have h₁ : Continuous fun x => fderiv ℝ (fderiv ℝ v) x (axis i) (axis j) :=
    ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply continuous_const
  exact h₁.sub (hd.continuous.clm_apply ((G.christoffel_continuous.clm_apply
    continuous_const).clm_apply continuous_const))

theorem classicalHessian_support (hc : HasCompactSupport v) :
    HasCompactSupport fun x => arr₂ (classicalHessian G v x) := by
  refine .intro (K := tsupport v) hc fun x hx => ?_
  have h₁ : fderiv ℝ v x = 0 := fderiv_of_notMem_tsupport ℝ hx
  have h₂ : fderiv ℝ (fderiv ℝ v) x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun h => hx (tsupport_fderiv_subset ℝ h)
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  change fderiv ℝ (fderiv ℝ v) x (axis i) (axis j) -
    fderiv ℝ v x (christoffel G.form x (axis i) (axis j)) = 0
  rw [h₁,h₂]
  exact sub_zero (0:𝕜)

theorem isSecond_test (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) : IsSecond G v where
  weak := ⟨_,((hasHessian_smooth hv).eq (.of_smooth hv)).1⟩
  square := by
    rw [size₂_congr ((hasHessian_smooth hv).eq (.of_smooth hv)).2]
    exact size₂_compact (classicalHessian_continuous hv) (classicalHessian_support hc)

/-- The pair of classes of two compact smooth functions. -/
def testPair (z : Test 𝕜 × Test 𝕜) : Pair 𝕜 :=
  (AEEqFun.mk z.1 z.1.continuous.aestronglyMeasurable,
    AEEqFun.mk z.2 z.2.continuous.aestronglyMeasurable)

/-- A compact smooth pair as an element of the first space. -/
def testFirst (G : LeafMetric) (z : Test 𝕜 × Test 𝕜) : CapFirst 𝕜 G :=
  ⟨testPair z,(isFirst_test z.1.contDiff z.1.hasCompactSupport).congr (AEEqFun.coeFn_mk _ _).symm,
    (z.2.continuous.memLp_of_hasCompactSupport z.2.hasCompactSupport).ae_eq
      (G.measure_ac.ae_le (AEEqFun.coeFn_mk _ _).symm)⟩

/-- A compact smooth pair as an element of the graph space. -/
def testGraph (η : Ioc (0:ℝ) 1) (G : LeafMetric) (z : Test 𝕜 × Test 𝕜) : CapGraph 𝕜 η G :=
  ⟨testPair z,(isFirst_test z.1.contDiff z.1.hasCompactSupport).congr (AEEqFun.coeFn_mk _ _).symm,
    (isFirst_test z.2.contDiff z.2.hasCompactSupport).congr (AEEqFun.coeFn_mk _ _).symm,
    (isSecond_test z.1.contDiff z.1.hasCompactSupport).congr (AEEqFun.coeFn_mk _ _).symm⟩

/-- A real linear map of the values acts on test pairs. -/
def mapTest (T : 𝕜 →L[ℝ] 𝕜') (z : Test 𝕜 × Test 𝕜) : Test 𝕜' × Test 𝕜' :=
  (TestFunction.postcompCLM T z.1,TestFunction.postcompCLM T z.2)

theorem map_testPair (T : 𝕜 →L[ℝ] 𝕜') (z : Test 𝕜 × Test 𝕜) :
    Pair.map T (testPair z) = testPair (mapTest T z) := by
  refine Prod.ext (AEEqFun.ext ?_) (AEEqFun.ext ?_)
  · refine (Pair.map_fst T _).trans ?_
    filter_upwards [AEEqFun.coeFn_mk z.1 z.1.continuous.aestronglyMeasurable (μ := volume),
      AEEqFun.coeFn_mk (mapTest T z).1 (mapTest T z).1.continuous.aestronglyMeasurable
        (μ := volume)] with x h₁ h₂
    exact (congrArg T h₁).trans h₂.symm
  · refine (Pair.map_snd T _).trans ?_
    filter_upwards [AEEqFun.coeFn_mk z.2 z.2.continuous.aestronglyMeasurable (μ := volume),
      AEEqFun.coeFn_mk (mapTest T z).2 (mapTest T z).2.continuous.aestronglyMeasurable
        (μ := volume)] with x h₁ h₂
    exact (congrArg T h₁).trans h₂.symm

end Tests

end Curvature.Strategy.CapSpaces
