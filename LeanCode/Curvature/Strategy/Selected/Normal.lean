import Curvature.Connection.Temporal.SlabFrame
import Curvature.Strategy.Provisional.Normal
import Curvature.Strategy.Selected.Cap
import Curvature.Strategy.Selected.Gluing

/-!
# Normal geometry of the selected cap

Lemma `st:fd152-4:normal`. The cap size and the bounds (B3) and (B4) of the reference bootstrap at
the end time are the hypotheses of `st:a28-normal-graph:prefix` in the original labels. The bounds
of the first two spatial derivatives, the continuity of the gradient of the metric in `L³`, the
curvature path in `H¹` and the path of the gradient of the lapse in `C¹([0,S];L²)` are glued from
the finitely many collars.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Strategy.Selected

open Atoms.NormalizedWeights (scaleH scaleK)
open CapSpaces (leafMetric)
open Extension.Classical (eSym)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open NormalGraph
open NormalLapse.Product (G n)
open Optical.Lapse (slab)
open Parabolic (spatialDeriv)
open Provisional (Choices)
open Restart.Completed (LeafMetrics)
open Restart.GraphSlab (interval)
open Sobolev (Gradient axis classicalGradient)
open Weighted (MemWeighted)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)
local instance : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

universe u

/-- The quantity `sup_x ∫ n|k| dt` of a normal product is that of its framed product. -/
theorem distortion_framed (S : Slab.{u}) {F : ℝ × X → S.M}
    (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F) :
    LeafHessian.distortion P S.τ = (Optical.Lapse.Labels.framed P S.setting).distortion := by
  refine iSup_congr fun x => setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have hk : ReferenceLapse.NormalEquation.second
      (Optical.Lapse.Labels.framed P S.setting).product r = P.second r :=
    funext fun y => second_label S P (z := (r,y)) ⟨hr,mem_univ y⟩
  refine congrArg ENNReal.ofReal ((dif_pos hr).trans (Eq.trans ?_ (dif_pos hr).symm))
  rw [hk]
  rfl

namespace Datum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A} {P : Choices p} {q : Numbers} (Y : Datum.{u} P q)

/-- The connection bounds in the original labels, from (B3) and (B4) at the end time. -/
theorem connection_bounds : Y.framed.ConnectionBounds q.m :=
  Slab.connection_bounds (𝒯 := Y.R.phases.fixed) Y.R.label q.m_pos.le
    (Y.bootstrap Y.S Y.R.S.positive le_rfl (some .b3) (by decide))
    (Y.bootstrap Y.S Y.R.S.positive le_rfl (some .b4) (by decide))

/-- The two forms of the quantity `D(S)` agree. -/
theorem distortion_label :
    LeafHessian.distortion (label_product Y.R.S.positive Y.development Y.smooth) Y.S =
      Y.framed.distortion := distortion_framed Y.R.S (Y.R.S.coords_product Y.R.label)

theorem distortion_le :
    LeafHessian.distortion (label_product Y.R.S.positive Y.development Y.smooth) Y.S ≤
      ENNReal.ofReal q.d := Y.distortion_label.trans_le Y.shear

/-- The cap size in the form used for the normal graph. -/
theorem reference_small : 2 * referenceSize (joined Y.D) ≤ ENNReal.ofReal q.ε := by
  refine (mul_le_mul_left ?_ _).trans Y.small
  rw [← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal q.two_le_Cprep

/-- **Lemma** `st:fd152-4:normal`, the conclusions of `st:a28-normal-graph:prefix` with
`Q = 2e^{2d_*}` in the original normal labels: the sizes of the cap datum, the comparison of the
metrics, the bounds of the derivatives of the metric and of the lapse, the frame in the labels, and
the cap spaces with their Hessian paths. The condition `d_* ≤ 1` is not used. -/
theorem normal_graph (hm : q.m ≤ 1) :
    let Z := joined Y.D
    let F := Y.R.S.coords Y.R.label
    let P := label_product Y.R.S.positive Y.development Y.smooth
    let B := Y.framed
    let Q := prefixConstant q.d
    let b₀ := eLpNorm (classicalGradient (scaleH Z.g)) 2 volume
    let U := ⨆ t ∈ Icc 0 Y.S, eLpNorm (classicalGradient (metricArray B t)) ⊤ volume
    let L := ⨆ t ∈ Icc 0 Y.S, eLpNorm (classicalGradient (metricArray B t)) 3 volume
    ((∀ j, MemWeighted ⊤ j (-1/2) (fun x => scaleH Z.g x - eSym) ∧
        MemWeighted ⊤ j (-3/2) (scaleK Y.s.val Z.k)) ∧
      Atoms.weightedSum 2 (-1/2) (fun x => scaleH Z.g x - eSym) +
        Atoms.weightedSum 1 (-3/2) (scaleK Y.s.val Z.k) ≤ 2 * referenceSize Z ∧
      b₀ = ENNReal.ofReal ((4:ℝ)^(-1/2 : ℝ)) * eLpNorm (classicalGradient Z.g) 2 volume ∧
      b₀ ≤ ENNReal.ofReal q.ε) ∧
    (∀ t ∈ Icc 0 Y.S, Comparable (G A₄ Y.R.S.g F t) Q) ∧
    (U < ⊤ ∧
      ⨆ t ∈ Icc 0 Y.S, eLpNorm (classicalGradient (metricArray B t)) 2 volume ≤
        ENNReal.ofReal (transportConstant Q) * (b₀ + ENNReal.ofReal q.m) ∧
      L ≤ ENNReal.ofReal (transportConstant Q ^ (2/3:ℝ)) *
        (b₀ + ENNReal.ofReal q.m) ^ (2/3:ℝ) * U ^ (1/3:ℝ) ∧
      ⨆ t : interval Y.R.S.positive,
        eLpNorm ((P.slice_metric t.property).differentialNorm (n A₄ Y.R.S.g Y.R.S.t F t)) 3
          (volumeMeasure (P.slice_metric t.property)) ≤
            ENNReal.ofReal (sixConstant Q ^ (1/2:ℝ) * q.m)) ∧
    (∀ t ∈ Icc 0 Y.S, ∀ (x : X) (i : Fin 3) (v : X),
      mfderiv S₃ A₄ (NormalLapse.leaf F t) x v = Y.R.S.frame (F (t,x)) i.succ ↔
        v = labelFrame B t x i) ∧
    ∃ h : LeafMetrics (G A₄ Y.R.S.g F) 0 Y.S Q, L < ⊤ ∧
      ∀ (𝕜 : Type) [RCLike 𝕜] (η : Ioc (0:ℝ) 1),
        (∀ t : Icc 0 Y.S, CapRealization 𝕜 η Q L.toReal (leafMetric h t)) ∧
          HessianPaths 𝕜 η h (labelFrame B) :=
  normal_graph_prefix Y.s.property.symm Y.R.S.positive Y.development Y.smooth Y.R.S.frame
    Y.R.S.orthonormal Y.R.S.first Y.R.S.smooth Y.length.2 Y.collars Y.reference_small hm
    Y.connection_bounds q.nonneg Y.distortion_le

/-- The metrics are comparable to the Euclidean metric with `Q = 2e^{2d_*}`. -/
theorem compared : Provisional.Compared Y.framed (prefixConstant q.d) := fun y hy v =>
  prefix_comparable Y.s.property.symm Y.R.S.positive Y.development Y.smooth q.nonneg
    Y.distortion_le hy.1 y.2 v

/-- The first two spatial derivatives of the lapse and of the metric are bounded. -/
theorem derivatives : ∃ C : ℝ, ∀ t ∈ Icc 0 Y.S, ∀ x : X,
    max ‖spatialDeriv Y.framed.n (t,x)‖ ‖spatialDeriv Y.framed.g (t,x)‖ ≤ C ∧
      max ‖spatialDeriv (spatialDeriv Y.framed.n) (t,x)‖
        ‖spatialDeriv (spatialDeriv Y.framed.g) (t,x)‖ ≤ C := by
  have hi : LinearMap.ker (cartesian : Chart.Form X →ₗ[ℝ] Coulomb.Mat₃) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun B hB => ContinuousLinearMap.ext fun v =>
      ContinuousLinearMap.ext fun w => by
        have h (i j : Fin 3) : B (axis i) (axis j) = 0 := congrFun (congrFun hB i) j
        rw [← Sobolev.sum_coord_axis v,← Sobolev.sum_coord_axis w]
        simp [map_sum,h]
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective
    (cartesian : Chart.Form X →ₗ[ℝ] Coulomb.Mat₃) hi
  obtain ⟨C₁,h₁⟩ := bounded_union Y.collars.lt Y.collars.cover
    fun j => (Y.collars.collar j).bounded_lapse 2
  obtain ⟨C₂,h₂⟩ := bounded_union Y.collars.lt Y.collars.cover (f := fun t x => Y.framed.g (t,x))
    fun j => (((Y.collars.collar j).bounded_metric 2).linear
      (LinearMap.toContinuousLinearMap L)).congr fun t _ => funext fun x =>
        (LinearMap.congr_fun hL (Y.framed.g (t,x))).symm
  exact ⟨max C₁ C₂,fun t ht x => ⟨max_le_max (h₁ t ht x).1 (h₂ t ht x).1,
    max_le_max (h₁ t ht x).2 (h₂ t ht x).2⟩⟩

/-- The gradient of the metric is a continuous path in `L³(dx)`, with finite supremum. -/
theorem gradient_three :
    ContinuousOn (classAt 3 volume fun t => classicalGradient (metricArray Y.framed t))
        (Icc 0 Y.S) ∧
      (∀ t ∈ Icc 0 Y.S,
        classAt 3 volume (fun t => classicalGradient (metricArray Y.framed t)) t =ᵐ[volume]
          classicalGradient (metricArray Y.framed t)) ∧
      ⨆ t ∈ Icc 0 Y.S, eLpNorm (classicalGradient (metricArray Y.framed t)) 3 volume < ⊤ := by
  obtain ⟨C,hC⟩ := bounded_union Y.collars.lt Y.collars.cover
    fun j => (Y.collars.collar j).bounded_metric 2
  have hb (t : ℝ) (ht : t ∈ Icc 0 Y.S) (x : X) :
      ‖classicalGradient (metricArray Y.framed t) x‖ ≤ √3 * C := by
    have h (i : Fin 3) : ‖fderiv ℝ (metricArray Y.framed t) x (axis i)‖ ≤ C :=
      ((fderiv ℝ (metricArray Y.framed t) x).le_opNorm _).trans
        (by rw [Sobolev.norm_axis,mul_one]; exact (hC t ht x).1)
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans (h 0)
    rw [PiLp.norm_eq_of_L2,← Real.sqrt_sq hC₀,← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq ?_)
    simp
  have hs (j : Fin Y.collars.N) := Y.collars.subset j
  have h (j : Fin Y.collars.N) := continuous_three (Y.collars.lt j)
    ((Y.collars.collar j).metric_path 0) fun t ht => hb t (hs j ht)
  have hc := continuous_union Y.collars.cover fun j => (h j).1
  have he (t : ℝ) (ht : t ∈ Icc 0 Y.S) :
      classAt 3 volume (fun t => classicalGradient (metricArray Y.framed t)) t =ᵐ[volume]
        classicalGradient (metricArray Y.framed t) := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (Y.collars.cover ▸ ht :
      t ∈ ⋃ j, Icc (Y.collars.a j) (Y.collars.b j))
    exact (h j).2 t hj
  refine ⟨hc,he,?_⟩
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine (iSup₂_le fun t ht => ?_).trans_lt (ENNReal.ofReal_lt_top (r := K))
  rw [← eLpNorm_congr_ae (he t ht),← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK t ht)

/-- The Cartesian curvature array in `(T,∂₁,∂₂,∂₃)` is a continuous path in `H¹(dx)`. -/
theorem curvature_path : Provisional.CurvaturePath Y.framed :=
  sobolev_union Y.R.S.positive Y.collars.lt Y.collars.cover
    fun j => (Y.collars.collar j).curvature_path 1

/-- The gradient of the lapse is continuously differentiable in `L²(dx)` on the closed interval,
with one-sided norm derivatives at the caps. The derivative is the class of `∂_t D_x n`. -/
theorem lapse_gradient :
    let f : ℝ → X → Gradient 3 ℝ := fun t => classicalGradient fun x => Y.framed.n (t,x)
    let f' : ℝ → X → Gradient 3 ℝ := fun t x => derivWithin (fun r => f r x) (Icc 0 Y.S) t
    ContDiffOn ℝ 1 (classAt 2 volume f) (Icc 0 Y.S) ∧
      (∀ t ∈ Icc 0 Y.S, classAt 2 volume f t =ᵐ[volume] f t) ∧
      ContinuousOn (classAt 2 volume f') (Icc 0 Y.S) ∧
      (∀ t ∈ Icc 0 Y.S, classAt 2 volume f' t =ᵐ[volume] f' t) ∧
      ∀ t ∈ Icc 0 Y.S,
        HasDerivWithinAt (classAt 2 volume f) (classAt 2 volume f' t) (Icc 0 Y.S) t := by
  intro f f'
  refine class_union Y.R.S.positive Y.collars.lt Y.collars.cover (k := ⊤) le_top
    (fun j => (Y.collars.collar j).lapse_path 0) fun t ht x => ?_
  have hn : Optical.Slab.Smooth (Icc 0 Y.S) Y.framed.n :=
    Connection.Temporal.slab_chart.mpr Y.framed.smooth_n
  have hs : Optical.Slab.Smooth (Icc 0 Y.S) (spatialDeriv Y.framed.n) := fun z hz =>
    Optical.Slab.Germ.spatial (hn z hz)
  let T : (X →L[ℝ] ℝ) →L[ℝ] Gradient 3 ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (axis i))
  have hd := T.hasFDerivAt.comp_hasDerivWithinAt t (hs.derivative ht x)
  exact hd.differentiableWithinAt.hasDerivWithinAt

/-- `D_x n ∈ C¹([0,S];L²(dx;ℝ³))`. -/
theorem gradient_path : Y.framed.GradientPath :=
  ⟨_,Y.lapse_gradient.1,Y.lapse_gradient.2.1⟩

end Datum
end Curvature.Strategy.Selected
