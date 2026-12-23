import Curvature.Aggregation.SpectralSum.SliceTrace
import Curvature.Measure.MetricWeights.Cartesian
import Curvature.Optical.PhaseSlab.Signed

/-!
# The density of the slices

For Lemma `st:fd147-1:tensor-annuli`. In the normal labels `dμ_t = ρ dx` with `ρ = √det g_t`, and
`dV₀ = ρ dt dx`. The density is smooth up to both caps and lies between `K⁻²` and `K²`. By
maximality on the open normal product and continuity to both caps it does not depend on time.
-/

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.SignedPrefix

open Angular (Space Sphere)
open IsManifold (chart_mem_maximalAtlas maximalAtlas)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (flatVolume lintegral_flatVolume sliceVolume sliceVolume_eq)
open SpectralSum

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {x : ℝ × Space} {t : ℝ}

/-- The matrix `(g_ij)` of the slice metric in the normal labels. -/
def metricMatrix (x : ℝ × Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  MetricWeights.matrix (X.datum.slab.h x.1) x.2

/-- The density `ρ = √det g_t` in the normal labels. -/
def rho (x : ℝ × Space) : ℝ := √(X.metricMatrix x).det

theorem metricMatrix_apply (x : ℝ × Space) (i j : Fin 3) :
    X.metricMatrix x i j = X.datum.slab.slice x (unitVec i) (unitVec j) := by
  rw [metricMatrix,MetricWeights.matrix,Chart.gram_apply,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply]
  rfl

theorem one_le_square : 1 ≤ C.K ^ 2 := one_le_pow₀ C.one_le_K

theorem rho_weight (x : ℝ × Space) :
    X.rho x = MetricWeights.weight (X.datum.slab.h x.1) x.2 := rfl

section Point

variable (hx : x.1 ∈ Icc 0 S)
include hx

/-- `K⁻² ≤ ρ ≤ K²`. -/
theorem rho_bounds : (C.K ^ 2)⁻¹ ≤ X.rho x ∧ X.rho x ≤ C.K ^ 2 := by
  have h1 := MetricWeights.matrix_bounds (X.datum.slab.riemannian x.1 hx) C.one_le_K
    (fun y v => X.compared (x.1,y) hx v) x.2
  have h2 := Real.rpow_le_rpow_of_exponent_le C.one_le_K (show (3/2:ℝ) ≤ 2 by norm_num)
  have h3 := Real.rpow_le_rpow_of_exponent_le C.one_le_K (show (-2:ℝ) ≤ -(3:ℝ)/2 by norm_num)
  rw [Real.rpow_neg (zero_le_one.trans C.one_le_K)] at h3
  rw [Real.rpow_two] at h2 h3
  exact ⟨h3.trans h1.1,h1.2.1.trans h2⟩

theorem rho_pos : 0 < X.rho x :=
  (inv_pos.mpr (zero_lt_one.trans_le one_le_square)).trans_le (X.rho_bounds hx).1

theorem metric_det_pos : 0 < (X.metricMatrix x).det := Real.sqrt_pos.mp (X.rho_pos hx)

end Point

theorem entry_contDiff (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => X.metricMatrix x i j) (closedSlab S) := by
  have h := ((Optical.Buffer.metric_contDiff X.datum.slab).clm_apply
    (contDiffOn_const (c := ((0:ℝ),unitVec i)))).clm_apply
      (contDiffOn_const (c := ((0:ℝ),unitVec j)))
  refine h.congr fun x _ => ?_
  rw [X.metricMatrix_apply,Optical.PhaseSlab.metric_slice,mul_zero,zero_add]

/-- The density is smooth up to both caps. -/
theorem rho_smooth : ContDiffOn ℝ ∞ X.rho (closedSlab S) := by
  refine ContDiffOn.sqrt ?_ fun x hx => (X.metric_det_pos hx.1).ne'
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun s _ => contDiffOn_const.mul
    (contDiffOn_prod fun i _ => X.entry_contDiff _ _)

/-- By maximality the density is the one of the initial slice. -/
theorem rho_initial (ht : t ∈ Icc 0 S) (x : Space) : X.rho (t,x) = X.rho (0,x) := by
  let d := X.datum.slab.ambient
  let χ := chartAt Space (0:Space)
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := chart_mem_maximalAtlas _
  have hS := X.datum.pos
  have hI (s : ℝ) (hs : s ∈ Ioo 0 S) : s ∈ times (Time.Domain.closedInterval hS) := by
    change s ∈ interior (Icc 0 S)
    rwa [interior_Icc]
  have hH : EqOn (d.meanIn χ) 0
      ((times (Time.Domain.closedInterval hS) : Set ℝ) ×ˢ χ.target) := by
    rintro ⟨s,y⟩ ⟨hs,hy⟩
    let a : times (Time.Domain.closedInterval hS) := ⟨s,hs⟩
    rw [d.meanIn_eq a hχ ⟨hs,hy⟩]
    have h1 := d.H_inChart a hχ a (x := y) (mem_univ _)
    exact h1.symm.trans (Optical.PhaseSlab.ambient_maximal X.datum.maximal (a,y))
  have h2 (s : ℝ) : X.rho (s,x) = NormalFoliation.density (b₃).toBasis (d.spatialIn χ) (s,x) := by
    have h3 : d.spatialIn χ (s,x) = X.datum.slab.h s x :=
      coefficients_self (X.datum.slab.h s) 0 x
    rw [NormalFoliation.density,h3]
    rfl
  have h3 : EqOn (fun s => X.rho (s,x)) (fun _ => X.rho (S/2,x)) (Ioo 0 S) := fun s hs => by
    change X.rho (s,x) = X.rho (S/2,x)
    rw [h2,h2]
    exact d.density_eq b₃ hχ hH (hI s hs) (hI _ ⟨by linarith,by linarith⟩) (mem_univ x)
  have h4 : ContinuousOn (fun s => X.rho (s,x)) (Icc 0 S) :=
    X.rho_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨hs,mem_univ _⟩
  have h5 := h3.of_subset_closure h4 continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo hS.ne).ge
  exact (h5 ht).trans (h5 (left_mem_Icc.mpr hS.le)).symm

/-! ### The measures -/

/-- `dμ_t = ρ dx`. -/
theorem slice_density (ht : t ∈ Icc 0 S) :
    X.sliceMeasure t = volume.withDensity fun x => ENNReal.ofReal (X.rho (t,x)) :=
  (sliceVolume_eq X.datum.slab b₃ ht).trans
    (MetricWeights.volume_eq (X.datum.slab.riemannian t ht))

theorem closedSlab_prod : (volume : Measure (ℝ × Space)).restrict (closedSlab S) =
    (volume.restrict (Icc 0 S)).prod volume := by
  rw [closedSlab,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]

/-- `dV₀ = ρ dt dx`. -/
theorem flat_density : X.dV₀ = (volume.restrict (closedSlab S)).withDensity
    fun x => ENNReal.ofReal (X.rho x) := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (X.rho x)) (volume.restrict (closedSlab S)) :=
    (X.rho_smooth.continuousOn.aemeasurable (slab_measurable S)).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_withDensity_eq_lintegral_mul₀ hm hf.aemeasurable]
  have hm' := hm.mul (hf.aemeasurable (μ := volume.restrict (closedSlab S)))
  refine (lintegral_flatVolume X.datum.slab hf).trans ?_
  rw [closedSlab_prod] at hm' ⊢
  rw [lintegral_prod _ hm']
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have h1 : Measurable fun x : Space => ENNReal.ofReal (X.rho (t,x)) :=
    (X.rho_smooth.continuousOn.comp_continuous (Continuous.prodMk_right t)
      fun x => ⟨ht,mem_univ x⟩).measurable.ennreal_ofReal
  have h2 := X.slice_density ht
  change sliceVolume X.datum.slab t = _ at h2
  change ∫⁻ x, f (t,x) ∂sliceVolume X.datum.slab t = _
  rw [h2]
  exact lintegral_withDensity_eq_lintegral_mul _ h1 (hf.comp measurable_prodMk_left)

end Curvature.Aggregation.SignedPrefix
