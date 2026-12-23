import Curvature.Terminal.WindowBounds.Entries
import Curvature.Terminal.WindowBounds.Lengths
import Curvature.Coulomb.Restart.Hessian
import Curvature.Terminal.WindowSize

/-!
# The window size in terms of the coefficients

For `st:fm198-1:coordinate-curvature`. On a compact time window of a normalized maximal development
let the metric be comparable with the Euclidean metric in a global chart of the labels, let the
lapse be in `[ν,1]`, and let the coefficients have the paths of the lemma. At each time of the
window the inverse of `X_s ∘ x⁻¹` is a global chart of the leaf. The components of all fields in the
geometric window size in this chart are the ones of the coefficient arrays. Hence the geometric
window size is at most `Λ⁴` times their sum.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.WindowBounds

open Bel (ChartPoint)
open Harmonic (X metricMatrix volumeMeasure)
open Harmonic.ExteriorChart.Orders (covariant secondBase connection)
open LeafInverse (globalChart globalChart_atlas)
open LowReference
open MetricWeights (Comparable)
open RicciCoordinates (Γ)
open Sobolev (axis classicalGradient)
open Temporal (Leaf inclusion)

local notation "S₃" => 𝓘(ℝ,X)
local notation "B" => Initial.basis
local notation "D₃" => RicciCoordinates.part

section Leaf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S₃ ∞ M]
    {γ : BilinearField S₃ M} (z : Diffeomorph S₃ S₃ M X ∞)

omit [IsManifold S₃ ∞ M] in
/-- The arrays of a metric in the global chart. -/
theorem metric_components (γ : BilinearField S₃ M) :
    metricMatrix (globalChart z) γ = components (GlobalChart.metric γ z) := rfl

variable (hγ : IsRiemannian S₃ γ)
include hγ

/-- The components of the covariant derivative of a field of forms. -/
theorem derivative_component {k : BilinearField S₃ M}
    (hk : Tensor.RegularOn B ∞ (Tensor.ofFormField k) univ) (A : Fin 3 → Fin 3) (y : X) :
    Tensor.inChart B (globalChart z)
      (Tensor.covariantDerivative B hγ.toSmoothMetric (Tensor.ofFormField k)) Fin.elim0 A y =
      covariant secondBase 1 A (metricMatrix (globalChart z) γ)
        (metricMatrix (globalChart z) k) y := by
  have h := Conversion.covariant_entry hγ (globalChart_atlas z)
    (F := fun n => hγ.covJets hk.coarea n) (u := secondBase)
    (K := metricMatrix (globalChart z) k) hk (fun n => hγ.covJets_succ hk.coarea n)
    (fun i j q hq => Conversion.form_entry (globalChart_atlas z) hq k ![i,j]) 1 A
    (show z.symm y ∈ (globalChart z).source from mem_univ _)
  rw [show globalChart z (z.symm y) = y from z.apply_symm_apply y] at h
  rw [← h,hγ.covJets_succ hk.coarea 0]
  rfl

/-- The components of the Hessian of a function. -/
theorem hessian_component {f : M → ℝ} (hf : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f) (A : Fin 2 → Fin 3) (y : X) :
    Tensor.inChart B (globalChart z) (Tensor.hessian B hγ.toSmoothMetric f) Fin.elim0 A y =
      D₃ (A 0) (D₃ (A 1) (f ∘ z.symm)) y -
        ∑ m, Γ (metricMatrix (globalChart z) γ) m (A 0) (A 1) y * D₃ m (f ∘ z.symm) y := by
  have hc := globalChart_atlas z
  have hy (y : X) : globalChart z (z.symm y) = y := z.apply_symm_apply y
  have hs := Tensor.smooth_scalar B isOpen_univ hf.contMDiffOn
  have h₁ (A : Fin 1 → Fin 3) (y : X) : Tensor.inChart B (globalChart z)
      (Tensor.covariantDerivative B hγ.toSmoothMetric (Tensor.scalar X f)) Fin.elim0 A y =
        D₃ (A 0) (f ∘ z.symm) y := by
    have h := Conversion.chart_step hγ hc hs
      (show z.symm y ∈ (globalChart z).source from mem_univ _) A
    rw [hy,Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,sub_zero] at h
    rw [h]
    congr 1
    funext y
    exact Tensor.inChart_scalar B hc f _ _ (mem_univ y)
  have h₂ := (Conversion.chart_step hγ hc (Tensor.smooth_covariantDerivative hγ.toSmoothMetric
    isOpen_univ hs) (show z.symm y ∈ (globalChart z).source from mem_univ _) A).trans
      (congrArg (_ - ·) (Fin.sum_univ_one _))
  rw [hy] at h₂
  rw [Tensor.hessian,h₂]
  refine congrArg₂ (· - ·) (congrArg (fun F => D₃ (A 0) F y) (funext fun y => h₁ _ y))
    (Finset.sum_congr rfl fun m _ => ?_)
  rw [h₁]
  rfl

end Leaf

section Development

universe u

variable {D : MaximalData.{u}} {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J h t ι F) (x : D.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X)

/-- The hypotheses of `st:fm198-1:coordinate-curvature` for the window `[a,b]` of positive length in
the normal product of a development, in a global chart x of the labels. The leaf metrics, the lapse
and the second forms are the fields in the coordinates `(t,x)`. -/
structure CoordinateWindow (a b Λ ν : ℝ) : Prop where
  lt : a < b
  subset : Icc a b ⊆ J.carrier
  one_le : 1 ≤ Λ
  lower : ν ∈ Ioc (0:ℝ) 1
  comparable : ∀ s ∈ Icc a b, Comparable (LowReference.chartMetric d x s) Λ
  lapse : ∀ s ∈ Icc a b, ∀ y, LowReference.chartLapse I h t F x s y ∈ Icc ν 1
  paths : CoefficientPaths a b (fun s => components (LowReference.chartMetric d x s))
    (LowReference.chartLapse I h t F x) fun s => components (LowReference.chartSecond d x s)

variable {d x} in
/-- The coefficient data of `st:fd180-4:crossing-coefficients` contain these hypotheses. -/
theorem _root_.Curvature.LowReference.CrossingCoefficients.window {a b l ν : ℝ}
    (H : CrossingCoefficients d x a b l ν) : CoordinateWindow d x a b l ν where
  lt := H.lt
  subset := H.subset
  one_le := H.one_le
  lower := H.lower
  comparable := H.comparable
  lapse := H.lapse
  paths := ⟨H.bounded_metric,H.bounded_inverse,H.bounded_lapse,H.bounded_reciprocal,H.metric_path,
    H.lapse_path,H.second_path⟩

/-- The global chart of a leaf, the inverse of `X_s ∘ x⁻¹`. -/
def leafChart (s : J) : Leaf J.toDomain t s ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X := (x.symm.trans (d.slice s)).symm

variable {d x}

/-- The leaf metric and the second form in the global chart of the leaf. -/
theorem leaf_components (s : J) :
    metric (g := h) (j := inclusion J.toDomain t s) (globalChart (leafChart d x s)) =
      components (LowReference.chartMetric d x s) ∧
    second (d.maximal_vacuum s) (globalChart (leafChart d x s)) =
      components (LowReference.chartSecond d x s) := by
  obtain ⟨h₁,h₂,-⟩ := chart_fields d x s
  rw [h₁,h₂]
  exact ⟨rfl,rfl⟩

variable {a b Λ ν : ℝ}

/-- The coefficient arrays of a window. -/
def CoordinateWindow.arrays (W : CoordinateWindow d x a b Λ ν) : ArrayData where
  a := a
  b := b
  g s := components (LowReference.chartMetric d x s)
  n := LowReference.chartLapse I h t F x
  k s := components (LowReference.chartSecond d x s)
  lt := W.lt
  paths := W.paths
  positive s hs y := by
    have hd := chart_data (d.maximal_vacuum ⟨s,W.subset hs⟩) _
      (globalChart_atlas (leafChart d x ⟨s,W.subset hs⟩))
    rw [(leaf_components _).1] at hd
    exact hd.positive y (mem_univ y)
  lapse_pos s hs y := W.lower.1.trans_le (W.lapse s hs y).1
  continuous s hs := by
    have hd := chart_data (d.maximal_vacuum ⟨s,W.subset hs⟩) _
      (globalChart_atlas (leafChart d x ⟨s,W.subset hs⟩))
    rw [(leaf_components _).2] at hd
    exact continuousOn_univ.mp hd.second.continuousOn

/-- The components of the jets of the curvature of the development in the basis `(T,∂₁,∂₂,∂₃)`. -/
theorem CoordinateWindow.frame_entry (W : CoordinateWindow d x a b Λ ν) {s : ℝ}
    (hs : s ∈ Icc a b) (q : ℕ) (w : Fin (4+q) → Slot) (y : X) :
    Conversion.frameEntry (d.maximal_vacuum ⟨s,W.subset hs⟩)
      (globalChart (leafChart d x ⟨s,W.subset hs⟩)) q w y = jet q w W.arrays (s,y) := by
  let z := leafChart d x ⟨s,W.subset hs⟩
  have he := Conversion.frameEntry_lower (d.maximal_vacuum ⟨s,W.subset hs⟩) q w
    (globalChart_atlas z) (show z.symm y ∈ (globalChart z).source from mem_univ _)
  rw [show globalChart z (z.symm y) = y from z.apply_symm_apply y,(leaf_components _).1,
    (leaf_components _).2] at he
  exact he

variable [MeasurableSpace M] [BorelSpace M]

attribute [local instance] Temporal.Space.leaf_countable

/-- The geometric window size of a leaf is at most `Λ⁴` times the sum of the norms of the
components. -/
theorem CoordinateWindow.size_le (W : CoordinateWindow d x a b Λ ν) {s : ℝ} (hs : s ∈ Icc a b) :
    d.geometricSize ⟨s,W.subset hs⟩ ≤ ENNReal.ofReal (Λ^(4:ℝ)) * sizeBound W.arrays := by
  let i := W.arrays
  let r : J := ⟨s,W.subset hs⟩
  let z := leafChart d x r
  let γ := d.space.slab.slice_metric r
  let k := (d.space.spacelike r).k
  let f : Leaf J.toDomain t r → ℝ := Real.log ∘ d.leafLapse r
  have hz : Comparable (GlobalChart.metric
      (inducedField S₃ I (inclusion J.toDomain t r) h) z) Λ := by
    have hc := W.comparable s hs
    rwa [(chart_fields d x r).1] at hc
  have hk : Tensor.RegularOn B ∞ (Tensor.ofFormField k) univ := (d.maximal_vacuum r).k_smooth B
  obtain ⟨hs₁,hs₂⟩ := leaf_components (d := d) (x := x) r
  have component (k : BilinearField S₃ (Leaf J.toDomain t r)) (A : Fin 2 → Fin 3) (y : X) :
      Tensor.inChart B (globalChart z) (Tensor.ofFormField k) Fin.elim0 A y =
        metricMatrix (globalChart z) k y (A 0) (A 1) := by
    have := Conversion.form_entry (globalChart_atlas z)
      (show z.symm y ∈ (globalChart z).source from mem_univ _) k A
    rwa [show globalChart z (z.symm y) = y from z.apply_symm_apply y] at this
  have hf : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f := fun p =>
    (Real.contDiffAt_log.mpr (d.leafLapse_positive r p).ne').comp_contMDiffAt (d.lapse_smooth r p)
  have cont {f : ArrayData → ChartPoint → ℝ} (hf : windows.TameH f) :
      Continuous fun y : X => f i (s,y) := (slice_smooth (hf.mem i).smooth hs).continuous
  have le {κ : Type} [Fintype κ] (p : ℝ≥0∞) (f : κ → ArrayData → ChartPoint → ℝ) :
      ENNReal.ofReal (Λ^(4:ℝ)) * ∑ A, eLpNorm (fun y : X => f A i (s,y)) p volume ≤
        ENNReal.ofReal (Λ^(4:ℝ)) * ∑ A, supNorm i p (f A) :=
    mul_le_mul_right (Finset.sum_le_sum fun A _ => le_supNorm i hs p (f A)) _
  have hR {a : ℕ} (ha : a ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) : eLpNorm (d.jetLength r a) p (d.volume r) ≤
      ENNReal.ofReal (Λ^(4:ℝ)) * ∑ w, supNorm i p (jet a w) := by
    refine le_trans ?_ (le p (jet a))
    have := jet_bound (d.maximal_vacuum r) z W.one_le hz ha hp
    rwa [funext fun w => funext fun y => W.frame_entry hs a w y] at this
  have hK {p : ℝ≥0∞} (hp : 1 ≤ p) : eLpNorm (d.secondLength r) p (d.volume r) ≤
      ENNReal.ofReal (Λ^(4:ℝ)) * ∑ A, supNorm i p (secondEntry A) := by
    refine (tensor_bound z γ W.one_le hz (by norm_num) (Tensor.ofFormField k)
      (fun A => cont (secondEntry_tame A)) (fun A y => ?_) hp).trans (le p secondEntry)
    exact (component k A y).trans (congrFun (congrFun (congrFun hs₂ y) (A 0)) (A 1))
  have hD : eLpNorm (d.secondDerivativeLength r) 2 (d.volume r) ≤
      ENNReal.ofReal (Λ^(4:ℝ)) * ∑ A, supNorm i 2 (derivativeEntry A) := by
    refine (tensor_bound z γ W.one_le hz (by norm_num) (Tensor.covariantDerivative B
      γ.toSmoothMetric (Tensor.ofFormField k)) (fun A => cont (derivativeEntry_tame A))
      (fun A y => ?_) one_le_two).trans (le 2 derivativeEntry)
    exact (derivative_component z γ hk A y).trans
      (congrArg₂ (fun G S => covariant secondBase 1 A G S y) hs₁ hs₂)
  have hN : eLpNorm (d.lapseSecondLength r) 3 (d.volume r) ≤
      ENNReal.ofReal (Λ^(4:ℝ)) * ∑ A, supNorm i 3 (lapseEntry A) := by
    refine (tensor_bound z γ W.one_le hz (by norm_num) (Tensor.covariantDerivative B
      γ.toSmoothMetric (Tensor.ofFormField (d.lapseSecond r))) (fun A => cont (lapseEntry_tame A))
      (fun A y => ?_) (by norm_num)).trans (le 3 lapseEntry)
    refine (derivative_component z γ (d.lapseSecond_regular r) A y).trans
      (congrArg₂ (fun G S => covariant secondBase 1 A G S y) hs₁ (funext fun y => ?_))
    ext a b
    exact congrArg (LowReference.chartLapse I h t F x s y * ·)
      (congrFun (congrFun (congrFun hs₂ y) a) b)
  have hl : f ∘ z.symm = fun y => Real.log (i.n s y) := rfl
  have hp₁ (j : Fin 3) (y : X) : D₃ j (f ∘ z.symm) y = logPartial j i (s,y) :=
    partial_log i (z := (s,y)) ⟨hs,mem_univ y⟩ j
  have hG : eLpNorm (d.logGradientLength r) ⊤ (d.volume r) ≤
      ENNReal.ofReal (Λ^(4:ℝ)) * ∑ j, supNorm i ⊤ (logPartial j) := by
    refine le_trans ?_ (le ⊤ logPartial)
    have h₁ := CoordinateDensity.differential_eLpNorm_le γ z.symm
      (EuclideanSpace.basisFun (Fin 3) ℝ) W.one_le hz (hf.mdifferentiable (by simp)) ⊤
    rw [show CoordinateDensity.differentialLength _ f = d.logGradientLength r from by
      rw [d.logGradientLength_eq]
      exact funext (GlobalChart.differentialLength_eq γ f)] at h₁
    refine h₁.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_)
    · refine Real.rpow_le_rpow_of_exponent_le W.one_le ?_
      norm_num
    · have h₂ := norm_le_sum (f := fun y => ‖classicalGradient (f ∘ z.symm) y‖) (C := 1)
        (fun j => cont (logPartial_tame j)) (fun y => ?_) (p := ⊤) le_top
      · rwa [ENNReal.ofReal_one,one_mul,eLpNorm_norm] at h₂
      · rw [one_mul,abs_of_nonneg (norm_nonneg _),EuclideanSpace.norm_eq]
        refine le_trans (le_of_eq ?_) (length_le_sum fun j => logPartial j i (s,y))
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs,sq_abs,← hp₁]
        rfl
  have hH : eLpNorm (d.accelerationDerivativeLength r) 3 (d.volume r) ≤
      ENNReal.ofReal (Λ^(4:ℝ)) * ∑ A, supNorm i 3 (logHessian A) := by
    have he : d.accelerationDerivativeLength r =
        fun p => γ.tensorNorm (Tensor.hessian B γ.toSmoothMetric f p) := by
      funext p
      have ha := Optical.smooth_gradient γ.toSmoothMetric isOpen_univ hf.contMDiffOn
      refine (Coulomb.length_cov_lower γ ha p).symm.trans ?_
      rw [← Coulomb.differential_lower γ f]
      exact Coulomb.length_hessian γ hf p
    rw [he]
    refine (tensor_bound z γ W.one_le hz (by norm_num) (Tensor.hessian B γ.toSmoothMetric f)
      (fun A => cont (logHessian_tame A)) (fun A y => ?_) (by norm_num)).trans (le 3 logHessian)
    refine (hessian_component z γ hf A y).trans ?_
    rw [logHessian]
    refine congrArg₂ (· - ·) (congrArg (fun F => D₃ (A 0) F y) (funext fun y => hp₁ _ y))
      (Finset.sum_congr rfl fun m _ => ?_)
    rw [hp₁]
    exact congrArg (fun G => Γ G m (A 0) (A 1) y * logPartial m i (s,y)) hs₁
  rw [Development.geometricSize,sizeBound]
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (hR (by norm_num) one_le_two)
      (hR (by norm_num) (by norm_num))) (hR (by norm_num) (by norm_num)))
      (hR le_rfl one_le_two)) (hK le_top)) (hK one_le_two)) (hK (by norm_num))) hD) hG) hH) hN

end Development

end Curvature.Terminal.WindowBounds
