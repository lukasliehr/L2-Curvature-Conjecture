import Curvature.Geometry.NormalLapse.Evolution
import Curvature.Geometry.NormalLapse.Relabel
import Curvature.Introduction.Development
import Curvature.Terminal.WindowBounds.Size

/-!
# The metric and the time derivative of the coordinate fields

For `st:fm198-1:coordinate-curvature`. In the coordinates `(t,x)` of a compact time window the
spacetime metric of a development is `-n²dt² + g_ij dx^i dx^j`, with coefficients which are smooth
up to the caps. The field `n⁻¹∂_t` is the future unit normal. The second form is `-(2n)⁻¹∂_tg_ij`,
by the evolution equation of the normal product. Hence `𝐃_{∂_t}∂_i = (∂_in)T - nk_i^j∂_j` for the
Levi-Civita connection of this metric, at the caps too.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.WindowBounds

open Bel (ChartPoint)
open Coulomb (Mat₃)
open Harmonic (X)
open LowReference
open Optical.Lapse.Labels (push)
open Optical.NormalizedPhase.Interval (dι incl)
open Sobolev (axis)
open Temporal (Leaf inclusion ambient)

local notation "S₃" => 𝓘(ℝ,X)

/-- The bilinear form of a matrix. -/
def formMap : Mat₃ →L[ℝ] Chart.Form X := LinearMap.toContinuousLinearMap {
  toFun := RicciCoordinates.form
  map_add' A C := by
    ext v w
    simp only [_root_.add_apply,RicciCoordinates.form_apply,Matrix.add_apply,add_mul,
      Finset.sum_add_distrib]
  map_smul' c A := by
    ext v w
    simp only [_root_.smul_apply,RicciCoordinates.form_apply,Matrix.smul_apply,smul_eq_mul,
      mul_assoc,Finset.mul_sum,RingHom.id_apply] }

theorem formMap_components (G : BilinearField S₃ X) (y : X) :
    formMap (components G y) = (G y : X →L[ℝ] X →L[ℝ] ℝ) := by
  refine ContinuousLinearMap.coe_injective ((RicciCoordinates.basis 3).ext fun i =>
    ContinuousLinearMap.coe_injective ((RicciCoordinates.basis 3).ext fun j => ?_))
  change RicciCoordinates.form (components G y) (RicciCoordinates.basis 3 i)
    (RicciCoordinates.basis 3 j) = G y (RicciCoordinates.basis 3 i) (RicciCoordinates.basis 3 j)
  rw [RicciCoordinates.basis_apply,RicciCoordinates.basis_apply,RicciCoordinates.form_axis]
  rfl

section Development

universe u

variable {D : MaximalData.{u}} {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    {d : Development D I J h t ι F} {x : D.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X}

variable (F x) in
/-- The normal product in the coordinates, `(s,y) ↦ X_s(x⁻¹(y))`. -/
def coordinateProduct (z : ℝ × X) : M := F (z.1,x.symm z.2)

include d in
/-- The differential of the leaf maps in the coordinates. -/
theorem leaf_chain (s : J) (y : X) (u : X) :
    mfderiv S₃ I (NormalLapse.leaf (coordinateProduct F x) s) y u =
      mfderiv S₃ I (ambient F s) (x.symm y) (mfderiv S₃ S₃ x.symm y u) :=
  DFunLike.congr_fun (mfderiv_comp y ((d.product.smooth s s.property).mdifferentiable (by simp) _)
    (x.symm.contMDiff.mdifferentiable (by simp) y)) u

/-- The leaf metric in the coordinates is the pullback of the spacetime metric. -/
theorem metric_leaf (s : J) (y u v : X) : LowReference.chartMetric d x s y u v =
    h (coordinateProduct F x (s,y))
      (mfderiv S₃ I (NormalLapse.leaf (coordinateProduct F x) s) y u)
      (mfderiv S₃ I (NormalLapse.leaf (coordinateProduct F x) s) y v) := by
  rw [leaf_chain (d := d),leaf_chain (d := d)]
  rfl

include d in
/-- The leaf directions are orthogonal to the normal. -/
theorem normal_leaf (s : J) (y u : X) : h (coordinateProduct F x (s,y))
    (normal I h t (coordinateProduct F x (s,y)))
    (mfderiv S₃ I (NormalLapse.leaf (coordinateProduct F x) s) y u) = 0 := by
  rw [leaf_chain (d := d),← d.slice_differential s]
  exact (d.maximal_vacuum s).normal (d.slice s (x.symm y)) _

variable {a b Λ ν : ℝ}

/-- The metric `-n²dt² + g_ij dx^i dx^j` in the coordinates of a window. -/
def CoordinateWindow.slab (W : CoordinateWindow d x a b Λ ν) :
    SlabMetric (Time.Domain.closedInterval W.lt) where
  n z := LowReference.chartLapse I h t F x z.1 z.2
  h z := LowReference.chartMetric d x z.1 z.2
  smooth_n := LowReference.window_slab (lapse_tame.mem W.arrays).smooth
  smooth_h := LowReference.window_slab (((metric_tame.mem W.arrays).linear formMap).congr
    fun z _ => (formMap_components (LowReference.chartMetric d x z.1) z.2).symm).smooth
  n_pos hp := W.lower.1.trans_le (W.lapse _ hp.1 _).1
  h_symm hp v w := by
    have := metric_leaf (d := d) (x := x) ⟨_,W.subset hp.1⟩
    exact (this _ v w).trans ((d.space.slab.metric.symm _ _ _).trans (this _ w v).symm)
  h_pos hp v hv := (mul_pos (inv_pos.mpr (zero_lt_one.trans_le W.one_le))
    (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (W.comparable _ hp.1 _ v).1

variable (W : CoordinateWindow d x a b Λ ν) {z : ChartPoint} (hz : z ∈ window a b)
include hz

/-- The metric of the window is the pullback of the spacetime metric under the product map, whose
differential takes `(τ,v)` to `τnT + dX_s(v)`. -/
theorem CoordinateWindow.slab_metric (u v : ChartPoint) : W.slab.metric z u v =
    h (coordinateProduct F x z) (push I h t (coordinateProduct F x) z u)
      (push I h t (coordinateProduct F x) z v) := by
  obtain ⟨s,y⟩ := z
  let r : J := ⟨s,W.subset hz.1⟩
  have h₀ (u : X) := normal_leaf (d := d) (x := x) r y u
  have h₁ := (d.maximal_vacuum r).unit (d.slice r (x.symm y))
  have h₂ (u : X) : h (coordinateProduct F x (s,y))
      (mfderiv S₃ I (NormalLapse.leaf (coordinateProduct F x) s) y u)
      (normal I h t (coordinateProduct F x (s,y))) = 0 :=
    (d.space.slab.metric.symm _ _ _).trans (h₀ u)
  have h₃ := metric_leaf (d := d) (x := x) r y
  have hb (c c' : ℝ) (N L L' : TangentSpace I (coordinateProduct F x (s,y)))
      (h₁ : h _ N N = -1) (h₂ : h _ N L' = 0) (h₃ : h _ L N = 0) :
      h _ (c • N + L) (c' • N + L') = -(c * c') + h _ L L' := by
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,h₁,h₂,h₃]
    ring
  rw [W.slab.metric_apply,Optical.Lapse.Labels.push_apply,Optical.Lapse.Labels.push_apply,
    normalVelocity,smul_smul,smul_smul]
  refine Eq.trans ?_ (hb _ _ _ _ _ h₁ (h₀ _) (h₂ _)).symm
  refine congrArg₂ (· + ·) ?_ (h₃ u.2 v.2)
  change -(Curvature.lapse I h t (coordinateProduct F x (s,y)))^2 * u.1 * v.1 = _
  ring

/-- The field `n⁻¹∂_t` is the future unit normal. -/
theorem CoordinateWindow.slab_normal : push I h t (coordinateProduct F x) z (W.slab.T z) =
    normal I h t (coordinateProduct F x z) := by
  rw [Optical.Lapse.Labels.push_apply,normalVelocity,SlabMetric.T,map_zero,add_zero]
  exact inv_smul_smul₀ (W.slab.n_pos hz).ne' _

/-- The second form is `-(2n)⁻¹∂_tg_ij`, by the evolution equation of the normal product. -/
theorem CoordinateWindow.shape_second (hd : d.Smooth) (i j : Fin 3) :
    shape W.slab i j z = components (LowReference.chartSecond d x z.1) z.2 i j := by
  obtain ⟨s,y⟩ := z
  let r : J := ⟨s,W.subset hz.1⟩
  have P := (d.smooth_product hd).2.1
  have Q := P.relabel x.symm
  have hn := (W.slab.n_pos hz).ne'
  have h₁ := (Q.metric_evolution r.property y (axis i) (axis j)).mono W.subset
  have h₂ : HasDerivWithinAt (fun r => gram W.slab i j (r,y))
      (-2 * NormalLapse.Product.n I h t (coordinateProduct F x) s y *
        Q.second s y (axis i) (axis j)) (Icc a b) s :=
    h₁.congr_of_mem (fun q hq => metric_leaf (d := d) (x := x) ⟨q,W.subset hq⟩ y _ _) hz.1
  have h₃ : Q.second s y (axis i) (axis j) =
      components (LowReference.chartSecond d x s) y i j := by
    rw [Q.second_apply r.property]
    refine Eq.trans ?_ (P.second_apply r.property (x.symm y)
      (mfderiv S₃ S₃ x.symm y (axis i)) (mfderiv S₃ S₃ x.symm y (axis j))).symm
    have hl := leaf_chain (d := d) (x := x) r y
    exact congrArg₂ (fun u v => -h (coordinateProduct F x (s,y))
      (d.space.slab.metric.toSmoothMetric.vectorDerivative (normal I h t)
        (coordinateProduct F x (s,y)) u) v) (hl _) (hl _)
  rw [shape,(part_window W.slab W.lt Subset.rfl (gram_smooth W.slab i j) hz).1,timeDerivative,
    h₂.derivWithin (uniqueDiffOn_Icc W.lt s hz.1),h₃]
  change -(1/2 * (W.slab.n (s,y))⁻¹ * (-2 * W.slab.n (s,y) * _)) = _
  field_simp

/-- **Lemma** `st:fm198-1:coordinate-curvature`, the derivative of the coordinate fields along the
normal curves: `𝐃_{∂_t}∂_i = (∂_in)T - nk_i^j∂_j`, with `k_i^j = k_im g^{mj}`. -/
theorem CoordinateWindow.time_derivative (hd : d.Smooth) (i : Fin 3) :
    W.slab.cov (fun _ => ((0:ℝ),axis i)) z (1,0) =
      spacePartial i (fun z => LowReference.chartLapse I h t F x z.1 z.2) z • W.slab.T z -
        LowReference.chartLapse I h t F x z.1 z.2 • ∑ j,
          (∑ m, components (LowReference.chartSecond d x z.1) z.2 i m *
            (components (LowReference.chartMetric d x z.1) z.2)⁻¹ m j) • ((0:ℝ),axis j) := by
  have h₁ := cov_mixed W.slab hz 0 i.succ
  rw [Fin.sum_univ_succ] at h₁
  refine h₁.trans ?_
  rw [sub_eq_add_neg,Finset.smul_sum,← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (congrArg (· • W.slab.T z)
    ((part_window W.slab W.lt Subset.rfl (n_smooth W.slab) hz).2 i))
    (Finset.sum_congr rfl fun l _ => ?_)
  rw [smul_smul,← neg_smul]
  refine congrArg (· • ((0:ℝ),axis l)) ?_
  change ∑ m, -(W.slab.n z * shape W.slab i m z) * dual W.slab m l z = _
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [W.shape_second hz hd]
  change -(W.slab.n z * _) * _ = -(W.slab.n z * (_ * _))
  rw [neg_mul,mul_assoc]
  rfl

end Development

end Curvature.Terminal.WindowBounds
