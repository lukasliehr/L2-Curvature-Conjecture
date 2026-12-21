import Curvature.Measure.Coarea.NullSetting.Optical
import Curvature.Measure.Coarea.Temporal.Volume
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Product volume with an inner-product model

The product chart model of st:geometry:normal-foliation is the ordinary
normed product. In st:coarea:null-setting, use the identity diffeomorphism
changing this model to its Hilbert sum for the volume construction.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.ZeroShift
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} (a : Data (E := E) I M)

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)
local notation "F" => WithLp 2 (ℝ × E)
local notation "B" => ModelWithCorners.transContinuousLinearEquiv A (ContinuousLinearEquiv.symm (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E))

def identity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] (I : Opens ℝ) :
    Diffeomorph (𝓘(ℝ,ℝ × E).transContinuousLinearEquiv
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm) 𝓘(ℝ,ℝ × E) (I × M) (I × M) ∞ :=
  (ContinuousLinearEquiv.toTransContinuousLinearEquiv _ _ _).symm

omit [FiniteDimensional ℝ E] [IsManifold S ∞ M] in
theorem noBoundary : (B).Boundaryless := by
  constructor
  rw [ModelWithCorners.transContinuousLinearEquiv_range,ModelWithCorners.range_eq_univ]
  rw [image_univ]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.surjective.range_eq

omit [FiniteDimensional ℝ E] [IsManifold S ∞ M] in
theorem change_invertible (p : I × M) : (mfderiv B A id p).IsInvertible :=
  ⟨(identity E M I).mfderivToContinuousLinearEquiv (by simp) p,rfl⟩

def hilbertMetric : BilinearField B (I × M) := inducedField B A id a.metric

theorem hilbert_smooth : SmoothMetric B (hilbertMetric a) := by
  letI := noBoundary (E := E)
  have he : ContMDiff B A ∞ (id : I × M → I × M) := (identity E M I).contMDiff
  apply smooth_inducedField a.smooth (he.mdifferentiable (by simp)) (chartExtensions_of_smooth he)
  intro p v w hv
  apply (change_invertible p).injective
  apply a.smooth.nondegenerate
  ext z
  obtain ⟨y,rfl⟩ := (change_invertible (E := E) p).surjective z
  exact DFunLike.congr_fun hv y

theorem hilbert_lorentz : IsLorentzian B (hilbertMetric a) := by
  have hd : finrank ℝ (ℝ × E) = finrank ℝ F :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toLinearEquiv.finrank_eq
  refine ⟨hilbert_smooth a,hd ▸ a.dimension_le,fun p => ?_⟩
  obtain ⟨L,hL⟩ := change_invertible (E := E) p
  obtain ⟨b,hb⟩ := a.lorentzian.frame p
  let e := finCongr hd
  refine ⟨(b.map L.symm.toLinearEquiv).reindex e,fun i j => ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply,hilbertMetric,inducedField_apply,← hL,
    Basis.reindex_apply,Basis.reindex_apply,Basis.map_apply,Basis.map_apply]
  change a.metric p (L (L.symm (b (e.symm i)))) (L (L.symm (b (e.symm j)))) = _
  rw [L.apply_symm_apply,L.apply_symm_apply,← ContinuousLinearMap.toBilinForm_apply,hb]
  have h0 : e ⟨0, by have := a.dimension_le; omega⟩ =
      ⟨0,by have := a.dimension_le; omega⟩ := rfl
  simp [Equiv.symm_apply_eq,h0]

theorem hilbert_gradient (u : I × M → ℝ) (hu : SmoothScalar A u) (p : I × M) :
    mfderiv B A id p (gradient B (hilbertMetric a) u p) = gradient A a.metric u p := by
  letI := noBoundary (E := E)
  have he : ContMDiff B A ∞ (id : I × M → I × M) := (identity E M I).contMDiff
  exact (hilbert_smooth a).gradient_map a.smooth (he.mdifferentiable (by simp))
    (chartExtensions_of_smooth he) (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq
    (fun _ _ _ => rfl) hu (fun _ => rfl) _

theorem hilbert_clock_square (p : I × M) :
    clockSquare B (hilbertMetric a) clock p = -((a.lapseValue p)⁻¹)^2 := by
  rw [← clock_square,clockSquare,hilbertMetric,inducedField_apply]
  change a.metric p (mfderiv B A id p (gradient B (hilbertMetric a) clock p))
    (mfderiv B A id p (gradient B (hilbertMetric a) clock p)) = _
  rw [hilbert_gradient a clock smooth_clock]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold S ∞ M] in
theorem hilbert_leaf (r : I) (x : M) (v : TangentSpace S x) :
    mfderiv B A id (r,x) (mfderiv S B (fun y => (r,y)) x v) =
      mfderiv S A (fun y => (r,y)) x v := by
  have hi : ContMDiff B A ∞ (id : I × M → I × M) := (identity E M I).contMDiff
  have hj : ContMDiff S B ∞ (fun y : M => (r,y)) := by simpa using leaf_smooth (E := E) r
  exact (mfderiv_comp_apply x (hi.mdifferentiable (by simp) _) (hj.mdifferentiable (by simp) _) v).symm

omit [IsManifold S ∞ M] in
theorem hilbert_leaf_metric (r : I) :
    inducedField S B (fun y => (r,y)) (hilbertMetric a) = a.h r := by
  rw [← a.leaf_metric]
  funext x
  ext u v
  rw [inducedField_apply,hilbertMetric,inducedField_apply,hilbert_leaf,hilbert_leaf]
  rfl

theorem hilbert_slab (hi : (I : Set ℝ).Nonempty) (hd : finrank ℝ E = 3) :
    TemporalSlab (V := E) B (hilbertMetric a) (domain a hi) clock (fun _ => M)
      (fun r x => (r,x)) := by
  letI := noBoundary (E := E)
  have h := slab a hi hd
  refine ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq.trans
    h.dimension, hd, hilbert_lorentz a, ?_, ?_, h.values, ?_, h.levels, h.embedding, ?_, ?_⟩
  · simpa using h.clock
  · intro p
    rw [hilbert_clock_square]
    exact neg_neg_of_pos (sq_pos_of_pos (inv_pos.mpr (a.lapse_pos p)))
  · intro p
    exact iff_of_true BoundarylessManifold.isInteriorPoint ((h.interior p).mp
      BoundarylessManifold.isInteriorPoint)
  · intro r
    simpa using h.smooth r
  · intro r x v w hv
    apply h.immersion r x
    rw [← hilbert_leaf (E := E) r x v,← hilbert_leaf (E := E) r x w,hv]

theorem hilbert_lapse (p : I × M) : lapse B (hilbertMetric a) clock p = a.lapseValue p := by
  rw [lapse,hilbert_clock_square,neg_neg,Real.sqrt_sq (inv_pos.mpr (a.lapse_pos p)).le,inv_inv]

theorem hilbert_normal (p : I × M) :
    mfderiv B A id p (Curvature.normal B (hilbertMetric a) clock p) = a.T p := by
  rw [Curvature.normal,map_smul,hilbert_gradient a clock smooth_clock,hilbert_lapse]
  exact (show -a.lapseValue p • gradient A a.metric clock p = a.T p by
    rw [← lapse_eq a p]; exact normal_eq a p)

variable {a} {hi : (I : Set ℝ).Nonempty} {u : I × M → ℝ} (h : Setting a hi u)

theorem hilbert_grad (p : I × M) :
    mfderiv B A id p (sliceGradient B (hilbertMetric a) clock u p) = h.grad p := by
  have he : ContMDiff B A ∞ (id : I × M → I × M) := (identity E M I).contMDiff
  have ht (w : TangentSpace B p) : mvfderiv B u p w = mvfderiv A u p (mfderiv B A id p w) :=
    mfderiv_comp_apply p (h.smooth_u.mdifferentiable p) (he.mdifferentiable (by simp) p) w
  rw [sliceGradient,map_add,map_smul,hilbert_gradient a _ h.smooth_u,ht,
    hilbert_normal,NullSetting.grad,product_gradient]
  rfl

include h in
theorem hilbert_setting :
    NullSetting (V := E) B (hilbertMetric a) (domain a hi) clock
      (fun _ => M) (fun r x => (r,x)) u := by
  letI := noBoundary (E := E)
  refine ⟨hilbert_slab a hi h.spatial,scalar_of_boundaryless ?_,scalar_of_boundaryless ?_,?_⟩
  · simpa using scalar_contMDiff h.smooth_t
  · simpa using scalar_contMDiff h.smooth_u
  · intro p hv
    have H := hilbert_grad h p
    rw [hv,map_zero] at H
    exact h.regular p H.symm

theorem hilbert_b (p : I × M) : (hilbert_setting h).b p = h.b p := by
  let X := sliceGradient B (hilbertMetric a) clock u p
  change (Real.sqrt (a.metric p (mfderiv B A id p X) (mfderiv B A id p X)))⁻¹ = _
  rw [show mfderiv B A id p X = h.grad p from hilbert_grad h p]
  rfl

theorem hilbert_optical : (hilbert_setting h).Optical ↔ h.Optical := by
  have he : ContMDiff B A ∞ (id : I × M → I × M) := (identity E M I).contMDiff
  have ht (p : I × M) (w : TangentSpace B p) :
      mvfderiv B u p w = mvfderiv A u p (mfderiv B A id p w) :=
    mfderiv_comp_apply p (h.smooth_u.mdifferentiable p) (he.mdifferentiable (by simp) p) w
  unfold NullSetting.Optical
  apply forall_congr'
  intro p
  rw [hilbert_b,NullSetting.Tu,NullSetting.Tu,ht,hilbert_normal,normal_eq]

variable (a) [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E]

def dV : Measure (I × M) := (hilbert_smooth a).volumeMeasure (stdOrthonormalBasis ℝ F)

theorem dV_eq (hi : (I : Set ℝ).Nonempty) (hd : finrank ℝ E = 3) :
    dV a = (hilbert_slab a hi hd).dV (stdOrthonormalBasis ℝ F) := by
  letI := noBoundary (E := E)
  rw [TemporalSlab.dV, ModelWithCorners.interior_eq_univ, Measure.restrict_univ]
  rfl

theorem dV_empty (hi : (I : Set ℝ) = ∅) : dV a = 0 := by
  letI : IsEmpty I := ⟨fun p => by have hp : p.val ∈ (I : Set ℝ) := p.property; rw [hi] at hp; exact hp⟩
  ext W _
  rw [Set.eq_empty_of_isEmpty W, measure_empty, measure_empty]

end Curvature.Coarea.ZeroShift
