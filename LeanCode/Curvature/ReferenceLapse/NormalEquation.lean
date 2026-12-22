import Curvature.ReferenceLapse.NormalEquation.Extension

/-!
# The differentiated maximal lapse equation

Part 16, `st:fd154-1:normal-equation`. The slab is a normal product over a time interval which may
include its endpoints, with a smooth metric up to the included faces. On every leaf of a maximal
vacuum slab the second form is symmetric with zero divergence, the lapse solves the maximal
equation, and its one-sided time derivative solves the differentiated equation.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse.NormalEquation
open Atlas (coefficients coefficients_apply vectorCoords vectorCoords_apply differential)
open Harmonic (X)
open NormalFoliation (slice k)
open Optical.AngularGeometry (NormalSlab)
open Optical.AngularGeometry.NormalSlab
open Optical.Slab (side)
open Tensor (ofFormField evaluate metricPair)

local notation "I" => 𝓘(ℝ,X)
local notation "𝕖" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    (D : NormalSlab J X M) {t : ℝ} (ht : t ∈ J.carrier) (x : M)

/-- The lapse on a leaf. -/
def lapse (t : ℝ) (x : M) : ℝ := D.n (t,x)

/-- The second form of a leaf. -/
def second (t : ℝ) : BilinearField I M := fun x => D.k (t,x)

/-- The derivative `w = ∂_t n` in the fixed product, one-sided at an included endpoint. -/
def lapseRate (t : ℝ) (x : M) : ℝ := derivWithin (fun s => D.n (s,x)) J.carrier t

/-- The vector field `A = 2n k(∇n)`, with both slots of k raised and one contracted with dn. -/
def current (t : ℝ) (x : M) : TangentSpace I x :=
  (2 * D.n (t,x)) • sharp (D.h t) (second D t) x (gradient I (D.h t) (lapse D t) x)

variable [IsManifold I ∞ M]

/-- The potential `V = |k|²`. -/
def potential : ℝ := Initial.normSq (D.riemannian t ht) (second D t) x

/-- The form `-∇²n + n Ric(g)` on a leaf. -/
def acceleration : Tensor (TangentSpace I x) 0 2 :=
  -Tensor.hessian Initial.basis (D.riemannian t ht).toSmoothMetric (lapse D t) x +
    lapse D t x • (D.riemannian t ht).toSmoothMetric.ricciJetTensor 0 x

/-- The scalar source `s = -2n⟨k,-∇²n + n Ric(g)⟩`. -/
def source : ℝ := -2 * D.n (t,x) *
  metricPair ((D.riemannian t ht).flat x) 0 2 (ofFormField (second D t) x) (acceleration D ht x)

omit [IsManifold I ∞ M] in
/-- A function is smooth when near each point it is a slice of a smooth function. -/
theorem smooth_of_slices [IsManifold I ∞ M] {f : M → ℝ}
    (H : ∀ x, ∃ (χ : OpenPartialHomeomorph M X) (W : Set (ℝ × X)) (F : ℝ × X → ℝ),
      χ ∈ maximalAtlas I ∞ M ∧ x ∈ χ.source ∧ IsOpen W ∧ (t,χ x) ∈ W ∧ ContDiffOn ℝ ∞ F W ∧
        slice F t =ᶠ[𝓝 (χ x)] f ∘ χ.symm) : ContMDiff I 𝓘(ℝ,ℝ) ∞ f := by
  intro x
  obtain ⟨χ,W,F,hχ,hx,ho,hz,hF,he⟩ := H x
  have h₁ : ContDiffAt ℝ ∞ (slice F t) (χ x) :=
    (hF.contDiffAt (ho.mem_nhds hz)).comp (χ x) (contDiffAt_const.prodMk contDiffAt_id)
  have h₂ := (h₁.congr_of_eventuallyEq he.symm).contMDiffAt.comp x
    (contMDiffAt_of_mem_maximalAtlas hχ hx)
  refine h₂.congr_of_eventuallyEq ?_
  filter_upwards [χ.open_source.mem_nhds hx] with y hy
  exact (congrArg f (χ.left_inv hy)).symm

namespace Extends
variable {D} {χ : OpenPartialHomeomorph M X} {W : Set (ℝ × X)} {n : ℝ × X → ℝ}
    {h : ℝ × X → Chart.Form X} {g : ℝ × X → Chart.Form (ℝ × X)} {x : M}
    (e : Extends D χ W n h g) (hx : x ∈ χ.source) (hz : (t,χ x) ∈ W)
include e ht hz

omit [IsManifold I ∞ M] in
theorem near : ∀ᶠ y in 𝓝 (χ x), (t,y) ∈ side J.carrier X ∩ W := by
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (e.block.isOpen.mem_nhds hz)] with y hy using ⟨⟨ht,mem_univ _⟩,hy⟩

omit [IsManifold I ∞ M] in
theorem lapse_slice : slice n t =ᶠ[𝓝 (χ x)] NormalEquation.lapse D t ∘ χ.symm := by
  filter_upwards [e.near ht hz] with y hy using e.lapse hy

omit [IsManifold I ∞ M] in
theorem rate_slice : slice (NormalFoliation.rate n) t =ᶠ[𝓝 (χ x)] lapseRate D t ∘ χ.symm := by
  filter_upwards [e.near ht hz] with y hy
  have hd := (e.block.lapse.contDiffAt (e.block.isOpen.mem_nhds hy.2)).differentiableAt (by simp)
  have hc : HasDerivAt (fun s : ℝ => (s,y)) ((1:ℝ),(0:X)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have h₁ : HasDerivAt (fun s => n (s,y)) (fderiv ℝ n (t,y) (1,0)) t :=
    hd.hasFDerivAt.comp_hasDerivAt t hc
  have h₂ : (fun s => D.n (s,χ.symm y)) =ᶠ[𝓝[J.carrier] t] fun s => n (s,y) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (e.block.isOpen.mem_nhds hy.2))] with s hs hs'
      using (e.lapse ⟨⟨hs,mem_univ _⟩,hs'⟩).symm
  change fderiv ℝ n (t,y) (1,0) = derivWithin (fun s => D.n (s,χ.symm y)) J.carrier t
  rw [h₂.derivWithin_eq (h₂.eq_of_nhdsWithin ht)]
  exact (h₁.hasDerivWithinAt.derivWithin
    (Time.uniqueDiff J.connected (nontrivial J) t ht)).symm

end Extends

variable {D}

omit [IsManifold I ∞ M] in
/-- Every point of a leaf has a block extending the slab in a given chart. -/
theorem extension_at (ht : t ∈ J.carrier) {χ : OpenPartialHomeomorph M X}
    (hχ : χ ∈ maximalAtlas I ∞ M) {x : M} (hx : x ∈ χ.source) :
    ∃ (W : Set (ℝ × X)) (n : ℝ × X → ℝ) (h : ℝ × X → Chart.Form X)
      (g : ℝ × X → Chart.Form (ℝ × X)), (t,χ x) ∈ W ∧ Extends D χ W n h g :=
  exists_extension D hχ ⟨ht,χ.map_source hx⟩

theorem smooth_lapse (ht : t ∈ J.carrier) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (lapse D t) :=
  smooth_of_slices (t := t) fun x => by
    obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht (chart_mem_maximalAtlas («I» := I) (n := ∞) x)
      (mem_chart_source X x)
    exact ⟨_,W,n,e.atlas,mem_chart_source X x,e.block.isOpen,hz,e.block.lapse,e.lapse_slice ht hz⟩

theorem smooth_rate (ht : t ∈ J.carrier) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (lapseRate D t) :=
  smooth_of_slices (t := t) fun x => by
    obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht (chart_mem_maximalAtlas («I» := I) (n := ∞) x)
      (mem_chart_source X x)
    exact ⟨_,W,_,e.atlas,mem_chart_source X x,e.block.isOpen,hz,e.block.rate_smooth e.block.lapse,
      e.rate_slice ht hz⟩

theorem smooth_second (ht : t ∈ J.carrier) :
    Tensor.RegularOn Initial.basis ∞ (ofFormField (second D t)) univ := by
  refine (Tensor.regularOn_ofFormField_iff _).mpr fun χ hχ i j y hy => ?_
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht hχ hx
  have h₁ : ContDiffAt ℝ ∞ (fun y => k n g (t,y) (Initial.basis i) (Initial.basis j)) (χ x) :=
    (((e.block.k_smooth.contDiffAt (e.block.isOpen.mem_nhds hz)).comp (χ x)
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine (h₁.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(e.represents ht hx hz).second] with y hy
  exact (congrArg (fun A : Chart.Form X => A (Initial.basis i) (Initial.basis j)) hy).symm

/-- Raising a slot of the second form commutes with the differential of a chart. -/
theorem Represents.shape_eq {G K : BilinearField I M} {χ : OpenPartialHomeomorph M X} {x : M}
    {W : Set (ℝ × X)} {n : ℝ × X → ℝ} {h : ℝ × X → Chart.Form X} {g : ℝ × X → Chart.Form (ℝ × X)}
    (r : Represents n h g χ t G K x) (hG : IsRiemannian I G)
    (B : NormalFoliation.Block W n h g) (hz : (t,χ x) ∈ W) (v : TangentSpace I x) :
    NormalFoliation.shape h (k n g) (t,χ x) (differential r.atlas r.source v) =
      differential r.atlas r.source (sharp G K x v) := by
  refine (B.spatial_invertible hz).injective (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨u,rfl⟩ := (differential r.atlas r.source).surjective w
  have h₁ : h (t,χ x) = coefficients χ G (χ x) := r.metric.eq_of_nhds
  rw [B.shape_lower hz,r.second_apply,h₁,coefficients_apply r.atlas r.source,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact (DFunLike.congr_fun ((hG.toSmoothMetric.invertible x).self_apply_inverse (K x v)) u).symm

theorem Extends.current_slice {χ : OpenPartialHomeomorph M X} {W : Set (ℝ × X)}
    {n : ℝ × X → ℝ} {h : ℝ × X → Chart.Form X} {g : ℝ × X → Chart.Form (ℝ × X)} {x : M}
    (e : Extends D χ W n h g) (ht : t ∈ J.carrier) (hx : x ∈ χ.source) (hz : (t,χ x) ∈ W) :
    slice (NormalFoliation.flux n h (k n g)) t =ᶠ[𝓝 (χ x)] vectorCoords χ (current D t) := by
  have hG := D.riemannian t ht
  filter_upwards [e.near ht hz,χ.open_target.mem_nhds (χ.map_source hx),e.lapse_slice ht hz,
    (e.represents ht hx hz).gradient_eq hG e.block hz (NormalEquation.smooth_lapse ht) e.block.lapse
      (e.lapse_slice ht hz)] with y hy hy' hn hg
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hy'
  rw [vectorCoords_apply e.atlas hq] at hg ⊢
  have hn' : n (t,χ q) = D.n (t,q) := hn.trans (congrArg (NormalEquation.lapse D t) (χ.left_inv hq))
  change (2 * n (t,χ q)) • NormalFoliation.shape h (k n g) (t,χ q)
    (NormalFoliation.grad h n (t,χ q)) = _
  rw [show NormalFoliation.grad h n (t,χ q) = _ from hg,hn',
    (e.represents ht hq hy.2).shape_eq hG e.block hy.2]
  exact ((differential e.atlas hq).map_smul _ _).symm

section Equation
variable (hv : D.Vacuum) (hm : D.Maximal)

omit x in
/-- The second form is symmetric on each leaf. -/
theorem second_symm (ht : t ∈ J.carrier) (x : M) (u v : TangentSpace I x) :
    second D t x u v = second D t x v u := by
  obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht
    (chart_mem_maximalAtlas («I» := I) (n := ∞) x) (mem_chart_source X x)
  exact (e.represents ht (mem_chart_source X x) hz).symmetric e.block hz u v

include hv hm

/-- The maximal lapse equation `Δn = n|k|²`, on the leaves at included endpoints too. -/
theorem lapse_equation : Harmonic.laplacian (D.riemannian t ht) (lapse D t) x =
    lapse D t x * potential D ht x := by
  have hx := mem_chart_source X x
  obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht
    (chart_mem_maximalAtlas («I» := I) (n := ∞) x) hx
  have r := e.represents ht hx hz
  have hl := e.lapse_slice ht hz
  rw [r.laplacian_eq (D.riemannian t ht) e.block hz (smooth_lapse ht) e.block.lapse hl,
    e.block.lapse_on inter_subset_right e.unique (fun _ => e.ricci_on hv)
      (fun _ => e.mean_zero hm) ⟨⟨ht,mem_univ _⟩,hz⟩,potential,
    show Initial.normSq (D.riemannian t ht) (second D t) x = _ from r.normSq_eq _ e.block hz]
  exact congrArg (· * _) (hl.eq_of_nhds.trans (congrArg (lapse D t) ((chartAt X x).left_inv hx)))

/-- The momentum constraint `div k = 0` on each leaf. -/
theorem second_divergence : Initial.divergence (D.riemannian t ht) (second D t) x = 0 := by
  have hx := mem_chart_source X x
  obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht
    (chart_mem_maximalAtlas («I» := I) (n := ∞) x) hx
  exact (e.represents ht hx hz).momentum (D.riemannian t ht) (smooth_second ht) e.block
    inter_subset_right e.unique (fun _ => e.ricci_on hv) (fun _ => e.mean_zero hm)
    ⟨⟨ht,mem_univ _⟩,hz⟩

/-- The differentiated equation `(-Δ+V)w = div A + s` on each leaf. -/
theorem rate_equation :
    -Harmonic.laplacian (D.riemannian t ht) (lapseRate D t) x +
        potential D ht x * lapseRate D t x =
      (D.riemannian t ht).divergence (current D t) x + source D ht x := by
  have hx := mem_chart_source X x
  obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht
    (chart_mem_maximalAtlas («I» := I) (n := ∞) x) hx
  let χ := chartAt X x
  have hG := D.riemannian t ht
  have r := e.represents ht hx hz
  have B := e.block
  have hl := e.lapse_slice ht hz
  have hw := e.rate_slice ht hz
  have hn : n (t,χ x) = D.n (t,x) :=
    hl.eq_of_nhds.trans (congrArg (lapse D t) (χ.left_inv hx))
  have hr : NormalFoliation.rate n (t,χ x) = lapseRate D t x :=
    hw.eq_of_nhds.trans (congrArg (lapseRate D t) (χ.left_inv hx))
  have hf : ContDiffOn ℝ ∞ (NormalFoliation.flux n h (k n g)) W :=
    (contDiffOn_const.mul B.lapse).smul (B.shape_smooth.clm_apply (B.grad_smooth B.lapse))
  have hA (u v : TangentSpace I x) : evaluate Fin.elim0 ![u,v] (acceleration D ht x) =
      NormalFoliation.accel h n (t,χ x) (differential r.atlas r.source u)
        (differential r.atlas r.source v) := by
    letI := tangent_finite I x
    have h₁ := r.hessian_eq hG B hz (smooth_lapse ht) B.lapse hl u v
    have h₂ : evaluate Fin.elim0 ![u,v] (hG.toSmoothMetric.ricciJetTensor 0 x) =
        hG.toSmoothMetric.ricciValue x u v := by
      rw [← Tensor.covariant_apply,SmoothMetric.ricciJetTensor,LinearEquiv.apply_symm_apply]
      rfl
    rw [acceleration,map_add,map_neg,map_smul,h₁,h₂,r.ricci_eq hG.toSmoothMetric,smul_eq_mul,
      show lapse D t x = n (t,χ x) from hn.symm]
    rfl
  have hd := B.differentiated inter_subset_right e.unique (fun _ => e.ricci_on hv)
    (fun _ => e.mean_zero hm) (z := (t,χ x)) ⟨⟨ht,mem_univ _⟩,hz⟩ 𝕖
  have hs : source D ht x = -2 * D.n (t,x) * _ :=
    congrArg (-2 * D.n (t,x) * ·) (r.pair_eq hG B hz hA)
  rw [r.laplacian_eq hG B hz (smooth_rate ht) (B.rate_smooth B.lapse) hw,potential,
    show Initial.normSq hG (second D t) x = _ from r.normSq_eq _ B hz,← hr,hd,hs,
    r.divergence_eq hG B hz hf (e.current_slice ht hx hz),hn]
  ring

end Equation

/-- **The differentiated maximal lapse equation.** On a maximal vacuum normal product, smooth up to
the included faces, the second form of every leaf is symmetric and has zero divergence, the lapse
solves `Δn = nV`, and its one-sided time derivative w solves `(-Δ+V)w = div A + s`. -/
theorem normal_equation (hv : D.Vacuum) (hm : D.Maximal) (ht : t ∈ J.carrier) (x : M) :
    (∀ u v : TangentSpace I x, second D t x u v = second D t x v u) ∧
    Harmonic.laplacian (D.riemannian t ht) (lapse D t) x = lapse D t x * potential D ht x ∧
    Initial.divergence (D.riemannian t ht) (second D t) x = 0 ∧
    -Harmonic.laplacian (D.riemannian t ht) (lapseRate D t) x +
        potential D ht x * lapseRate D t x =
      (D.riemannian t ht).divergence (current D t) x + source D ht x :=
  ⟨second_symm ht x,lapse_equation ht x hv hm,second_divergence ht x hv hm,
    rate_equation ht x hv hm⟩

end Curvature.ReferenceLapse.NormalEquation
