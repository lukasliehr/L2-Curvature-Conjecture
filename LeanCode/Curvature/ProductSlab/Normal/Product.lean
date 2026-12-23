import Curvature.Geometry.TensorEvaluation
import Curvature.Optical.PhaseSlab.Kernels
import Curvature.Optical.AngularGeometry.SlabRules
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Normal products for the optical integration

Definition `st:fm158-1:normal-product`. The geometry is a normal slab on `[0,S]` with complete
slice metrics, lapse in `[1/2,3/2]` and bounded second form. Its unit normal, connection, second
form and slice gradient are `slab.T`, `slab.cov`, `slab.k` and `slab.grad`. The measures `dt dμ_t`
and `dV = n dt dμ_t` on `ℝ × Σ` come from the kernel of the leaf volumes, have the densities
`√det g` and `√|det 𝐠| = n √det g` in product charts, and give zero measure to the caps.
-/

open Filter Set Module Manifold IsManifold MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Chart (Form Lin)
open ClosedData (coords productForm)
open NormalFoliation.OrientedVolume (timeFirst timeFirst_zero timeFirst_succ)
open Slab (side coord)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (D : NormalSlab J E M) {p : ℝ × M}

/-- The second form of the leaves is symmetric, at the time caps too. The connection has no
torsion and the unit normal is orthogonal to the coordinate fields. -/
theorem k_symm (hp : p.1 ∈ J.carrier) (u v : E) : D.k p u v = D.k p v u := by
  let χ := preferred (E := E) p
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas p
  have hx : p.2 ∈ χ.source := preferred_source p
  let Q := D.chart hχ (isOpen_univ (X := ℝ))
  have hq : (coords χ p,(0:ℝ)) ∈ Q.R := ⟨point_region hp,mem_univ _⟩
  have hg (v w : ℝ × E) : D.metricIn χ (coords χ p) v w = D.metric p v w := by
    have h := D.metricIn_frame hχ hx v w
    simp only [χ,frame_preferred] at h
    exact h
  have key (u v : E) : D.k p u v =
      D.metricIn χ (coords χ p) (rep χ D.T (coords χ p)) (Q.Γ (coords χ p) (0,u) (0,v)) := by
    have h := LocalMetric.compatible (P := Q) (Y := fun q => rep χ D.T q.1)
      (Z := fun _ => ((0:ℝ),v)) (.lift (D.smooth_T χ hχ)) contDiffOn_const hq (0,u)
    have he : EqOn (fun z => D.metricIn χ z (rep χ D.T z) ((0:ℝ),v)) (fun _ => 0)
        (region J χ) := fun z hz => by
      obtain ⟨q,-,hy,rfl⟩ := region_point hz
      change D.metricIn χ (coords χ q) (rep χ D.T (coords χ q)) ((0:ℝ),v) = 0
      rw [rep_coords hy,PositivePhase.frame_T hχ hy,D.TIn_pair ⟨hz.1.1,hz.2.2⟩,mul_zero,neg_zero]
    have hd : Q.D (fun q => D.metricIn χ q.1 (rep χ D.T q.1) ((0:ℝ),v)) (coords χ p,(0:ℝ))
        (0,u) = 0 := by
      have h := ((region_near he (point_region hp)).fderivWithin_eq (𝕜 := ℝ)
        (he (point_region hp))).trans (fderivWithin_const_apply (𝕜 := ℝ) (0:ℝ))
      exact congrArg (fun L : Lin (ℝ × E) ℝ => L (0,u)) h
    rw [LocalMetric.cov_const] at h
    change Q.D (fun q => D.metricIn χ q.1 (rep χ D.T q.1) ((0:ℝ),v)) (coords χ p,(0:ℝ)) (0,u) =
      D.metricIn χ (coords χ p) (D.cov p D.T (0,u)) (0,v) +
        D.metricIn χ (coords χ p) (rep χ D.T (coords χ p))
          (Q.Γ (coords χ p) (0,u) (0,v)) at h
    rw [hd,hg] at h
    rw [D.k_apply]
    linarith
  rw [key,key,LocalMetric.Γ_symm hq]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The absolute determinant of the matrix of `-n²dt² + g` is `n² det g`. -/
theorem spacetime_density (b : Basis (Fin 3) ℝ E) {χ : OpenPartialHomeomorph M E} {z : ℝ × E}
    (hz : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target) :
    √|(Chart.gram (D.metricIn χ z) (timeFirst b)).det| =
      D.lapseIn χ z * √|(Chart.gram (D.spatialIn χ z) b).det| := by
  have h0 (i : Fin 3) : Chart.gram (D.metricIn χ z) (timeFirst b) 0 i.succ = 0 := by
    rw [Chart.gram_apply,timeFirst_zero,timeFirst_succ,D.metricIn_apply]
    simp
  have h1 : Chart.gram (D.metricIn χ z) (timeFirst b) 0 0 = -(D.lapseIn χ z)^2 := by
    rw [Chart.gram_apply,timeFirst_zero,D.metricIn_apply]
    simp
  have h2 : (Chart.gram (D.metricIn χ z) (timeFirst b)).submatrix Fin.succ Fin.succ =
      Chart.gram (D.spatialIn χ z) b := Matrix.ext fun i j => by
    rw [Matrix.submatrix_apply,Chart.gram_apply,Chart.gram_apply,timeFirst_succ,timeFirst_succ,
      D.metricIn_apply]
    simp
  rw [Bel.Cuts.FaceDensity.det_first _ h0,h1,h2,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (D.lapseIn_pos hz).le]

end Curvature.Optical.AngularGeometry.NormalSlab

namespace Curvature.ProductSlab

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (sliceVolume sliceKernel sliceKernel_apply)
open NormalFoliation.OrientedVolume (timeFirst)
open Tensor (ofFormField)
open Optical.PhaseSlab (density density_continuousOn lintegral_sliceVolume measurable_extension
  smooth_continuousOn)

/-- A normal product `[0,S] × Σ` with the metric `-n²dt² + g(t)` over a Hausdorff second countable
three-manifold without boundary. All fields have local smooth extensions at the two caps. -/
structure NormalProduct (E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] where
  S : ℝ
  pos : 0 < S
  slab : NormalSlab (Time.Domain.closedInterval pos) E M
  complete : ∀ t (ht : t ∈ Icc 0 S), (slab.riemannian t ht).LengthComplete
  lapse : ∀ t ∈ Icc 0 S, ∀ x, slab.n (t,x) ∈ Icc (1/2) (3/2)
  /-- The bound of the second form in the metric of the leaves. -/
  K : ℝ
  K_nonneg : 0 ≤ K
  second : ∀ t (ht : t ∈ Icc 0 S) x,
    (slab.riemannian t ht).tensorNorm (ofFormField (fun y => slab.k (t,y)) x) ≤ K

namespace NormalProduct

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] (P : NormalProduct E M) {p : ℝ × M} {t : ℝ}

/-- The slab `[0,S] × Σ`. -/
def carrier : Set (ℝ × M) := Icc 0 P.S ×ˢ univ

/-- The unit normal is unit timelike, and it is future directed since `dt(T) = n⁻¹ > 0`. -/
theorem T_unit (hp : p.1 ∈ Icc 0 P.S) :
    P.slab.metric p (P.slab.T p) (P.slab.T p) = -1 ∧ 0 < (P.slab.T p).1 := by
  have hn : 0 < P.slab.n p := P.slab.positive p.1 hp p.2
  refine ⟨?_,inv_pos.mpr hn⟩
  rw [P.slab.metric_apply]
  change -(P.slab.n p)^2 * (P.slab.n p)⁻¹ * (P.slab.n p)⁻¹ + P.slab.h p.1 p.2 0 0 = -1
  rw [map_zero,add_zero]
  field_simp

/-- The bound of the second form on two leaf vectors. -/
theorem k_le (ht : t ∈ Icc 0 P.S) (x : M) (u v : E) :
    |P.slab.k (t,x) u v| ≤ P.K * P.slab.length (t,x) u * P.slab.length (t,x) v :=
  ((P.slab.riemannian t ht).form_le (fun y => P.slab.k (t,y)) x u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (P.second t ht x)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

section Measures

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {f : ℝ × M → ℝ≥0∞}

/-- The Borel measure `dt dμ_t`, carried by the slab. -/
def joint : Measure (ℝ × M) := (volume.restrict (Icc 0 P.S)) ⊗ₘ sliceKernel P.slab

/-- The Borel measure `dV = n dt dμ_t`, carried by the slab. -/
def dV : Measure (ℝ × M) := P.joint.withDensity fun p => ENNReal.ofReal (P.slab.n p)

instance : SFinite P.joint := inferInstanceAs (SFinite (_ ⊗ₘ _))

instance : SFinite P.dV := inferInstanceAs (SFinite (P.joint.withDensity _))

theorem lintegral_joint (hf : Measurable f) :
    ∫⁻ p, f p ∂P.joint = ∫⁻ t in Icc 0 P.S, ∫⁻ x, f (t,x) ∂sliceVolume P.slab t :=
  Measure.lintegral_compProd hf

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] in
theorem carrier_measurable : MeasurableSet P.carrier := measurableSet_Icc.prod .univ

/-- Any null set of times gives a null set, in particular the two caps. -/
theorem joint_null {N : Set ℝ} (hN : MeasurableSet N) (h : volume N = 0) :
    P.joint (N ×ˢ univ) = 0 := by
  rw [joint,Measure.compProd_apply_prod hN .univ]
  exact setLIntegral_measure_zero _ _
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self h)

theorem dV_null {N : Set ℝ} (hN : MeasurableSet N) (h : volume N = 0) : P.dV (N ×ˢ univ) = 0 :=
  withDensity_absolutelyContinuous _ _ (P.joint_null hN h)

/-- Both measures give zero to the two caps. -/
theorem caps_null : P.joint ({0,P.S} ×ˢ univ) = 0 ∧ P.dV ({0,P.S} ×ˢ univ) = 0 :=
  have h : volume ({0,P.S} : Set ℝ) = 0 := (toFinite _).measure_zero _
  ⟨P.joint_null (toFinite _).measurableSet h,P.dV_null (toFinite _).measurableSet h⟩

/-- Both measures are carried by the slab. -/
theorem outside_null : P.joint P.carrierᶜ = 0 ∧ P.dV P.carrierᶜ = 0 := by
  have h : P.joint P.carrierᶜ = 0 := by
    have he : P.carrierᶜ = (Icc 0 P.S)ᶜ ×ˢ (univ : Set M) := by
      ext p
      simp [carrier]
    rw [he,joint,Measure.compProd_apply_prod measurableSet_Icc.compl .univ]
    exact setLIntegral_measure_zero _ _ (by
      rw [Measure.restrict_apply measurableSet_Icc.compl,compl_inter_self,measure_empty])
  exact ⟨h,withDensity_absolutelyContinuous _ _ h⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The lapse is Borel on the slab. -/
theorem lapse_measurable :
    Measurable (P.carrier.indicator fun p => ENNReal.ofReal (P.slab.n p)) :=
  measurable_extension P.carrier_measurable
    (ENNReal.continuous_ofReal.comp_continuousOn (smooth_continuousOn P.slab.smooth_lapse))

/-- Integration with respect to `dV`, with its factor n. -/
theorem lintegral_dV (hf : Measurable f) : ∫⁻ p, f p ∂P.dV =
    ∫⁻ t in Icc 0 P.S, ∫⁻ x, f (t,x) * ENNReal.ofReal (P.slab.n (t,x)) ∂sliceVolume P.slab t := by
  have h : (fun p => ENNReal.ofReal (P.slab.n p)) =ᵐ[P.joint]
      P.carrier.indicator fun p => ENNReal.ofReal (P.slab.n p) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp P.outside_null.1] with p hp
    rw [indicator_of_mem (not_notMem.mp hp)]
  rw [dV,withDensity_congr_ae h,lintegral_withDensity_eq_lintegral_mul _ P.lapse_measurable hf,
    P.lintegral_joint (P.lapse_measurable.mul hf)]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => lintegral_congr fun x => ?_
  rw [Pi.mul_apply,indicator_of_mem (show (t,x) ∈ P.carrier from ⟨ht,mem_univ _⟩),mul_comm]

variable {χ : OpenPartialHomeomorph M E}

/-- The slice volumes of a function supported in a chart, written with an arbitrary factor. -/
private theorem chart_integral (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hf : Measurable f)
    (hs : ∀ p : ℝ × M, p.2 ∉ χ.source → f p = 0) :
    ∫⁻ t in Icc 0 P.S, ∫⁻ x, f (t,x) ∂sliceVolume P.slab t =
      ∫⁻ z in Icc 0 P.S ×ˢ χ.target,
        f (z.1,χ.symm z.2) * ENNReal.ofReal (density P.slab χ z) := by
  have hS : MeasurableSet (Icc 0 P.S ×ˢ χ.target) :=
    measurableSet_Icc.prod χ.open_target.measurableSet
  have hc : ContinuousOn (fun z : ℝ × E => (z.1,χ.symm z.2)) (Icc 0 P.S ×ˢ χ.target) :=
    continuous_fst.continuousOn.prodMk
      (χ.continuousOn_symm.comp continuous_snd.continuousOn fun z hz => hz.2)
  have hm : AEMeasurable (fun z : ℝ × E =>
      f (z.1,χ.symm z.2) * ENNReal.ofReal (density P.slab χ z))
        ((volume.prod volume).restrict (Icc 0 P.S ×ˢ χ.target)) :=
    (hf.comp_aemeasurable (hc.aemeasurable hS)).mul
      ((density_continuousOn P.slab hχ).aemeasurable hS).ennreal_ofReal
  rw [Measure.volume_eq_prod,setLIntegral_prod _ hm]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  exact lintegral_sliceVolume P.slab hχ ht (hf.comp measurable_prodMk_left)
    fun x hx => by_contra fun h => hx (hs (t,x) h)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The density of the leaf volume is `√det g` in the coordinates of an orthonormal basis. -/
theorem density_det (b : OrthonormalBasis (Fin 3) ℝ E) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {z : ℝ × E} (hz : z ∈ Icc 0 P.S ×ˢ χ.target) :
    density P.slab χ z = √(Chart.gram (P.slab.spatialIn χ z) b.toBasis).det :=
  (metricDensity_basis _ b _).trans (metricDensity_of_positive b
    (P.slab.spatialIn_symm hz hχ) (P.slab.spatialIn_pos hz hχ))

/-- In a product chart `dt dμ_t` has the density `√det g(t)`. -/
theorem joint_chart (b : OrthonormalBasis (Fin 3) ℝ E) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hf : Measurable f) (hs : ∀ p : ℝ × M, p.2 ∉ χ.source → f p = 0) :
    ∫⁻ p, f p ∂P.joint = ∫⁻ z in Icc 0 P.S ×ˢ χ.target, f (z.1,χ.symm z.2) *
      ENNReal.ofReal √(Chart.gram (P.slab.spatialIn χ z) b.toBasis).det := by
  rw [P.lintegral_joint hf,P.chart_integral hχ hf hs]
  exact setLIntegral_congr_fun (measurableSet_Icc.prod χ.open_target.measurableSet)
    fun z hz => by rw [P.density_det b hχ hz]

/-- In a product chart `dV` has the density `√|det 𝐠| = n √det g(t)`. -/
theorem dV_chart (b : OrthonormalBasis (Fin 3) ℝ E) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hf : Measurable f) (hs : ∀ p : ℝ × M, p.2 ∉ χ.source → f p = 0) :
    (∫⁻ p, f p ∂P.dV = ∫⁻ z in Icc 0 P.S ×ˢ χ.target, f (z.1,χ.symm z.2) *
      ENNReal.ofReal (P.slab.lapseIn χ z *
        √(Chart.gram (P.slab.spatialIn χ z) b.toBasis).det)) ∧
    ∀ z ∈ Icc 0 P.S ×ˢ χ.target,
      √|(Chart.gram (P.slab.metricIn χ z) (timeFirst b.toBasis)).det| =
        P.slab.lapseIn χ z * √(Chart.gram (P.slab.spatialIn χ z) b.toBasis).det := by
  have hd (z) (hz : z ∈ Icc 0 P.S ×ˢ χ.target) :
      √|(Chart.gram (P.slab.spatialIn χ z) b.toBasis).det| =
        √(Chart.gram (P.slab.spatialIn χ z) b.toBasis).det :=
    metricDensity_of_positive b (P.slab.spatialIn_symm hz hχ) (P.slab.spatialIn_pos hz hχ)
  refine ⟨?_,fun z hz => by rw [P.slab.spacetime_density _ hz,hd z hz]⟩
  let F (p : ℝ × M) := f p * P.carrier.indicator (fun p => ENNReal.ofReal (P.slab.n p)) p
  have hF : Measurable F := hf.mul P.lapse_measurable
  have h : ∫⁻ p, f p ∂P.dV = ∫⁻ t in Icc 0 P.S, ∫⁻ x, F (t,x) ∂sliceVolume P.slab t := by
    rw [P.lintegral_dV hf]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => lintegral_congr fun x => ?_
    simp only [F]
    rw [indicator_of_mem (show (t,x) ∈ P.carrier from ⟨ht,mem_univ _⟩)]
  rw [h,P.chart_integral hχ hF fun p hp => by simp only [F,hs p hp,zero_mul]]
  refine setLIntegral_congr_fun (measurableSet_Icc.prod χ.open_target.measurableSet) fun z hz => ?_
  simp only [F]
  rw [indicator_of_mem (show (z.1,χ.symm z.2) ∈ P.carrier from ⟨hz.1,mem_univ _⟩),
    P.density_det b hχ hz,ENNReal.ofReal_mul (P.slab.lapseIn_pos hz).le,mul_assoc]
  rfl

/-- Both measures are finite on compact sets. -/
theorem locally_finite : IsLocallyFiniteMeasure P.joint ∧ IsLocallyFiniteMeasure P.dV := by
  have h : IsLocallyFiniteMeasure P.joint := ⟨fun p => by
    let χ := chartAt E p.2
    have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas p.2
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (χ.open_target.mem_nhds (mem_chart_target E p.2))
    let V : Set M := χ.source ∩ χ ⁻¹' Metric.ball (χ p.2) r
    have hV : IsOpen V := χ.isOpen_inter_preimage Metric.isOpen_ball
    have hU : IsOpen ((univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV
    refine ⟨univ ×ˢ V,hU.mem_nhds ⟨mem_univ _,mem_chart_source E p.2,Metric.mem_ball_self hr⟩,?_⟩
    have hK : IsCompact (Icc 0 P.S ×ˢ Metric.closedBall (χ p.2) r) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hd : ContinuousOn (density P.slab χ) (Icc 0 P.S ×ˢ Metric.closedBall (χ p.2) r) :=
      (density_continuousOn P.slab hχ).mono (prod_mono_right hb)
    rw [← lintegral_indicator_one hU.measurableSet,
      P.lintegral_joint (measurable_one.indicator hU.measurableSet),
      P.chart_integral hχ (measurable_one.indicator hU.measurableSet)
        fun q hq => indicator_of_notMem (fun h => hq h.2.1) _]
    calc _ ≤ ∫⁻ z in Icc 0 P.S ×ˢ χ.target, (Icc 0 P.S ×ˢ Metric.closedBall (χ p.2) r).indicator
            (fun z => ENNReal.ofReal (density P.slab χ z)) z := by
          refine setLIntegral_mono' (measurableSet_Icc.prod χ.open_target.measurableSet)
            fun z hz => ?_
          by_cases h : (z.1,χ.symm z.2) ∈ (univ : Set ℝ) ×ˢ V
          · have h2 := h.2.2
            rw [mem_preimage,χ.right_inv hz.2] at h2
            have h3 : z ∈ Icc 0 P.S ×ˢ Metric.closedBall (χ p.2) r :=
              ⟨hz.1,Metric.ball_subset_closedBall h2⟩
            rw [indicator_of_mem h,indicator_of_mem h3,Pi.one_apply,one_mul]
          · rw [indicator_of_notMem h,zero_mul]
            exact zero_le
      _ ≤ ∫⁻ z in Icc 0 P.S ×ˢ Metric.closedBall (χ p.2) r,
            ENNReal.ofReal (density P.slab χ z) := by
          rw [← lintegral_indicator hK.measurableSet]
          exact setLIntegral_le_lintegral _ _
      _ < ⊤ := (hd.integrableOn_compact hK).lintegral_lt_top⟩
  refine ⟨h,⟨fun p => ?_⟩⟩
  obtain ⟨U,hU,hf⟩ := P.joint.finiteAt_nhds p
  refine ⟨interior U,interior_mem_nhds.mpr hU,?_⟩
  rw [dV,withDensity_apply _ isOpen_interior.measurableSet]
  have hle : ∀ᵐ q ∂P.joint, ENNReal.ofReal (P.slab.n q) ≤ ENNReal.ofReal (3/2) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp P.outside_null.1] with q hq
    exact ENNReal.ofReal_le_ofReal (P.lapse q.1 (not_notMem.mp hq).1 q.2).2
  refine (lintegral_mono_ae (ae_restrict_of_ae hle)).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono interior_subset).trans_lt hf)

end Measures

end NormalProduct

end Curvature.ProductSlab
