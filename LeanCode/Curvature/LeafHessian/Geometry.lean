import Curvature.ClassicalLapse.MetricComparison.General
import Curvature.LeafHessian.Comparison
import Curvature.ReferenceLapse.Low.Estimates

/-!
# Comparison in the original normal coordinates

`st:a25-leaf-inverse:geometry`. The first variation `∂ₜg = -2nk` holds at every time of a smooth
normal product, one-sided at the two faces, and `|k(v,v)| ≤ |k| g(v,v)`. The comparison of
`LeafHessian.Comparison` then bounds the metric of a leaf by the initial one. It is proved for a
normal product inside a Lorentzian four-manifold and for the explicit metric `-n²dt² + g(t)`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology
noncomputable section

namespace Curvature.LeafHessian
open GlobalChart (metric)
open Harmonic (X)
open LeafInverse (fluxError)
open MetricWeights (Comparable matrix)
open Optical.AngularGeometry (NormalSlab)
open ReferenceLapse (chart_refl)
open Tensor (ofFormField)

local notation "I" => 𝓘(ℝ,X)

section Product
open NormalLapse.Product (G n)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I₄ : ModelWithCorners ℝ E H}
    [IsManifold I₄ ∞ M] [TopologicalSpace N] [ChartedSpace X N] [IsManifold I ∞ N]
    {g : BilinearField I₄ M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    (P : NormalLapse.Product (V := X) I₄ g J t F)

open Classical in
/-- The scalar `n|k|_{g(r)}` on the leaf at time `r`, and zero outside the time interval. -/
def rate (r : ℝ) (x : N) : ℝ := if h : r ∈ J.carrier then
  n I₄ g t F r x * (P.slice_metric h).tensorNorm (ofFormField (P.second r) x) else 0

/-- The quantity `D(s) = sup_x ∫₀ˢ n|k|_{g(t)} dt`. -/
def distortion (s : ℝ) : ℝ≥0∞ := ⨆ x, ∫⁻ r in Icc 0 s, ENNReal.ofReal (rate P r x)

theorem rate_bound {r : ℝ} (hr : r ∈ J.carrier) (x : N) (v : TangentSpace I x) :
    |n I₄ g t F r x * P.second r x v v| ≤ rate P r x * G I₄ g F r x v v := by
  have hn : 0 < n I₄ g t F r x := lapse_pos (P.timelike _)
  rw [rate,dif_pos hr,abs_mul,abs_of_pos hn,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (ClassicalLapse.quadratic_bound (P.slice_metric hr) (P.second r) x v) hn.le

/-- The comparison in a global chart of the labels, with the explicit thresholds. -/
theorem product_comparison (z : Diffeomorph I I N X ∞) {S s K γ η : ℝ} (hJ : J.carrier = Icc 0 S)
    (hK : 1 ≤ K) (hγ : γ ∈ Ioo (0:ℝ) (1/10)) (hs : s ∈ Icc 0 S) (hη : η ≤ initialTolerance K γ)
    (hi : eLpNorm (metricError z (G I₄ g F 0)) ⊤ volume ≤ ENNReal.ofReal (K * η))
    (hD : distortion P s ≤ ENNReal.ofReal (timeTolerance γ)) :
    Comparable (metric (G I₄ g F s) z) 2 ∧
      eLpNorm (fluxError z (G I₄ g F s)) ⊤ volume +
        eLpNorm (inverseError z (G I₄ g F s)) ⊤ volume ≤ ENNReal.ofReal γ := by
  have hm {r : ℝ} (hr : r ∈ Icc 0 S) : r ∈ J.carrier := hJ.symm ▸ hr
  refine family_comparison z (k := P.second) (n := n I₄ g t F) (a := rate P) hK hγ hs hη
    (fun r hr => P.slice_metric (hm hr)) (fun r hr x v => ?_)
    (fun r hr x v => rate_bound P (hm hr) x v) hi hD
  rw [← hJ]
  exact P.metric_evolution (hm hr) x v v

end Product

/-- **Lemma `st:a25-leaf-inverse:geometry`.** The numbers `d_*` and `η_*` depend only on `K` and
`γ`. The product map `F` identifies `[0,S] × ℝ³` with the spacetime, so the matrices are those of
the induced metrics in the original coordinates `x`. -/
theorem normal_comparison {K γ : ℝ} (hK : 1 ≤ K) (hγ : γ ∈ Ioo (0:ℝ) (1/10)) :
    ∃ d η₀ : ℝ, 0 < d ∧ 0 < η₀ ∧
    ∀ (E H M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (I₄ : ModelWithCorners ℝ E H)
      [IsManifold I₄ ∞ M] (g : BilinearField I₄ M) (J : Time.Domain) (t : M → ℝ) (F : ℝ × X → M)
      (P : NormalLapse.Product (V := X) I₄ g J t F) (S s η : ℝ),
      0 < S → S ≤ 1 → J.carrier = Icc 0 S → s ∈ Icc 0 S → 0 < η → η ≤ η₀ →
      let G := NormalLapse.Product.G I₄ g F
      eLpNorm (fun x => euclideanOperator (matrix (G 0) x - 1)) ⊤ volume ≤
        ENNReal.ofReal (K * η) →
      ⨆ x, ∫⁻ r in Icc 0 s, ENNReal.ofReal (rate P r x) ≤ ENNReal.ofReal d →
      Comparable (G s) 2 ∧
        eLpNorm (fun x => euclideanOperator
            (√(matrix (G s) x).det • (matrix (G s) x)⁻¹ - 1)) ⊤ volume +
          eLpNorm (fun x => euclideanOperator ((matrix (G s) x)⁻¹ - 1)) ⊤ volume ≤
            ENNReal.ofReal γ := by
  refine ⟨timeTolerance γ,initialTolerance K γ,timeTolerance_pos hγ,initialTolerance_pos hK hγ.1,?_⟩
  intro E H M _ _ _ _ _ _ I₄ _ g J t F P S s η _ _ hJ hs _ hη G hi hD
  have h := product_comparison P (Diffeomorph.refl I X ∞) hJ hK hγ hs hη
    (by unfold metricError; rw [chart_refl]; exact hi) hD
  unfold fluxError inverseError at h
  rwa [chart_refl] at h

section Slab
open ReferenceLapse.NormalEquation (second extension_at)

variable {J : Time.Domain} {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold I ∞ N]
    (D : NormalSlab J X N)

/-- The first variation `∂ₜg = -2nk` of the metric `-n²dt² + g(t)`, one-sided at an included
endpoint. -/
theorem slab_evolution {r : ℝ} (hr : r ∈ J.carrier) (x : N) (u v : TangentSpace I x) :
    HasDerivWithinAt (fun q => D.h q x u v) (-2 * D.n (r,x) * second D r x u v) J.carrier r := by
  let χ := chartAt X x
  have hx : x ∈ χ.source := mem_chart_source X x
  obtain ⟨W,m,h,b,hw,e⟩ := extension_at (D := D) hr
    (chart_mem_maximalAtlas («I» := I) (n := ∞) x) hx
  have R := e.represents hr hx hw
  let L := Atlas.differential R.atlas R.source
  have hl : m (r,χ x) = D.n (r,x) := (e.lapse ⟨⟨hr,mem_univ _⟩,hw⟩).trans
    (congrArg (fun y => D.n (r,y)) (χ.left_inv hx))
  have hd := NormalFoliation.time_derivative
    (((e.block.dh hw).clm_apply (differentiableAt_const (L u))).clm_apply
      (differentiableAt_const (L v)))
  rw [NormalFoliation.form_derivative (e.block.dh hw),e.block.metric_evolution hw,
    R.second_apply,hl] at hd
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hr
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (e.block.isOpen.mem_nhds hw))] with q hq hq'
  have h₁ : h (q,χ x) = Atlas.coefficients χ (D.h q) (χ x) := e.spatial ⟨⟨hq,mem_univ _⟩,hq'⟩
  dsimp only [L]
  rw [h₁,Atlas.coefficients_apply R.atlas hx,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

open Classical in
/-- The scalar `n|k|_{g(r)}` of the metric `-n²dt² + g(t)`, and zero outside the interval. -/
def slabRate (r : ℝ) (x : N) : ℝ := if h : r ∈ J.carrier then
  D.n (r,x) * (D.riemannian r h).tensorNorm (ofFormField (second D r) x) else 0

/-- The comparison for the explicit metric `-n²dt² + g(t)` on `[0,S] × N` in a global chart. -/
theorem slab_comparison (z : Diffeomorph I I N X ∞) {S s K γ η : ℝ} (hJ : J.carrier = Icc 0 S)
    (hK : 1 ≤ K) (hγ : γ ∈ Ioo (0:ℝ) (1/10)) (hs : s ∈ Icc 0 S) (hη : η ≤ initialTolerance K γ)
    (hi : eLpNorm (metricError z (D.h 0)) ⊤ volume ≤ ENNReal.ofReal (K * η))
    (hD : ⨆ x, ∫⁻ r in Icc 0 s, ENNReal.ofReal (slabRate D r x) ≤
      ENNReal.ofReal (timeTolerance γ)) :
    Comparable (metric (D.h s) z) 2 ∧
      eLpNorm (fluxError z (D.h s)) ⊤ volume + eLpNorm (inverseError z (D.h s)) ⊤ volume ≤
        ENNReal.ofReal γ := by
  have hm {r : ℝ} (hr : r ∈ Icc 0 S) : r ∈ J.carrier := hJ.symm ▸ hr
  refine family_comparison z (k := second D) (n := fun r x => D.n (r,x)) (a := slabRate D)
    hK hγ hs hη (fun r hr => D.riemannian r (hm hr)) (fun r hr x v => ?_) (fun r hr x v => ?_) hi hD
  · rw [← hJ]
    exact slab_evolution D (hm hr) x v v
  · have hn := D.positive r (hm hr) x
    rw [slabRate,dif_pos (hm hr),abs_mul,abs_of_pos hn,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ClassicalLapse.quadratic_bound (D.riemannian r (hm hr)) (second D r) x v) hn.le

end Slab

end Curvature.LeafHessian
