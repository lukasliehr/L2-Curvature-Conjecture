import Curvature.Initial.Continuity.Intrinsic
import Curvature.Optical.Buffer.ExteriorFields
import Curvature.ReferenceLapse.Low.Hessian

/-!
# The exterior fields of a normal product on `[0,S] × ℝ³`

For `st:fm094-1:coefficient-input` and `st:fd180-3:prefix-record`. The lapse and the metric
coefficients of a normal product over a closed interval are fields in four Cartesian coordinates.
Vacuum and maximality pass to them. The measures and the Cartesian lengths of the slices are the
intrinsic ones of the slice metric, one sided at the caps.
-/

open Filter Set Manifold IsManifold Module Matrix MeasureTheory
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Angular (Space Sphere)
open Buffer (coefMatrix symMatrix coefMatrix_apply coefMatrix_symm form_eq quadratic_coef
  symMatrix_val symMatrix_smooth)
open Chart (Form Lin)
open Einstein (Sym symmetric point spacetime spacePart entryMap)
open Einstein.BottomConstraints (domain inside mem_domain mem_inside)
open Exterior.GreenLapse (Metric)
open Green.LogLapse (K dK)
open Harmonic (volumeMeasure)
open MetricWeights (Comparable)
open Parabolic.Graph (gradientLength)
open Sobolev (axis)

variable {S : ℝ} {pos : 0 < S} (D : NormalSlab (Time.Domain.closedInterval pos) Space Space)
    (e : ℕ → ℝ) {t : ℝ}

theorem space_lapse : Slab.Smooth (Icc 0 S) D.n := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  exact D.smooth_n (chartAt Space x) (chart_mem_maximalAtlas x) t ht x (mem_chart_source _ x)

theorem space_slice : Slab.Smooth (Icc 0 S) D.slice := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  have h := D.smooth_h (chartAt Space x) (chart_mem_maximalAtlas x) t ht x (mem_chart_source _ x)
  exact h.congr (.of_forall fun z => coefficients_self (D.h z.1) x z.2)

theorem space_symm (ht : t ∈ Icc 0 S) (x v w : Space) :
    D.slice (t,x) v w = D.slice (t,x) w v := (D.riemannian t ht).symm x v w

/-- The lapse and the metric coefficients in four Cartesian coordinates, with an envelope. -/
def cartesian : Exterior.Fields where
  S := S
  n := D.n ∘ spacetime.symm
  g := symMatrix ∘ D.slice ∘ spacetime.symm
  e := e

theorem cartesian_lapse (t : ℝ) (x : Space) : (D.cartesian e).lapse t x = D.n (t,x) :=
  congrArg D.n (spacetime.symm_apply_apply (t,x))

theorem cartesian_g {z : Einstein.X} (hz : z 0 ∈ Icc 0 S) :
    ((D.cartesian e).g z).val = coefMatrix (D.slice (spacetime.symm z)) :=
  symMatrix_val fun v w => D.space_symm hz _ v w

theorem cartesian_spatial (ht : t ∈ Icc 0 S) (x : Space) :
    (D.cartesian e).spatial t x = coefMatrix (D.slice (t,x)) :=
  (D.cartesian_g e (z := point t x) ht).trans
    (congrArg (fun p => coefMatrix (D.slice p)) (spacetime.symm_apply_apply (t,x)))

/-- The slice metric is the form with the coefficients of the fields. -/
theorem cartesian_form (ht : t ∈ Icc 0 S) (x : Space) :
    D.h t x = RicciCoordinates.form ((D.cartesian e).spatial t x) :=
  (form_eq _).symm.trans (congrArg _ (D.cartesian_spatial e ht x).symm)

theorem coef_definite (ht : t ∈ Icc 0 S) (x : Space) : (coefMatrix (D.slice (t,x))).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr
    (coefMatrix_symm fun v w => D.space_symm ht x v w)) fun v hv => ?_
  rw [star_trivial]
  refine lt_of_lt_of_eq ?_ (quadratic_coef _ (WithLp.toLp 2 v)).symm
  exact (D.riemannian t ht).positive _ _ fun h => hv (congrArg WithLp.ofLp h)

theorem cartesian_definite {z : Einstein.X} (hz : z 0 ∈ Icc 0 S) :
    ((D.cartesian e).g z).val.PosDef := by
  rw [D.cartesian_g e hz]
  exact D.coef_definite (t := z 0) hz _

theorem spatial_definite (ht : t ∈ Icc 0 S) (x : Space) :
    ((D.cartesian e).spatial t x).PosDef := by
  rw [D.cartesian_spatial e ht]
  exact D.coef_definite ht x

private theorem extends_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × Space → F} (hf : Slab.Smooth (Icc 0 S) f) :
    ∀ z ∈ domain S univ, Coarea.ExtendsAt ∞ (domain S univ) z (f ∘ spacetime.symm) := by
  intro z hz
  obtain ⟨U,g,ho,hu,hg,he⟩ := (hf (spacetime.symm z) ⟨hz.1,mem_univ _⟩).open_extension
  exact ⟨g ∘ spacetime.symm,spacetime.symm ⁻¹' U,ho.preimage spacetime.symm.continuous,hu,
    hg.comp spacetime.symm.contDiff.contDiffOn (mapsTo_preimage _ _),
    fun y hy => he ⟨⟨hy.1.1,mem_univ _⟩,hy.2⟩⟩

/-- The product metric is smooth on the open time interior and its Ricci form vanishes there. -/
theorem interior_metric (hv : D.Vacuum) : Chart.IsMetricOn D.metric (Ioo 0 S ×ˢ univ) ∧
    ∀ z ∈ Ioo 0 S ×ˢ (univ : Set Space), Chart.ricci D.metric z = 0 := by
  let P := D.chart (chart_mem_maximalAtlas (I := 𝓘(ℝ,Space)) (n := ∞) (0:Space))
    (isOpen_univ (X := ℝ))
  have hg : P.g = D.metric := D.metricIn_space 0
  have hK : ∀ z ∈ Ioo 0 S ×ˢ (univ : Set Space), z ∈ P.toPatch.K := fun z hz =>
    mem_patchK.mpr ⟨Ioo_subset_Icc_self hz.1,mem_univ _⟩
  rw [← hg]
  refine ⟨⟨isOpen_Ioo.prod isOpen_univ,P.smooth_g.mono hK,fun z hz => P.symm z (hK z hz),
    fun z hz => P.invertible z (hK z hz)⟩,fun z hz => ?_⟩
  refine chart_ricci hv _ _ z ⟨?_,mem_univ _,mem_univ _⟩
  change z ∈ interior (Icc 0 S ×ˢ univ)
  rw [interior_prod_eq,interior_Icc,interior_univ]
  exact hz

/-- The metric of the fields is the product metric in four Cartesian coordinates. -/
theorem cartesian_metric {z : ℝ × Space} (hz : z.1 ∈ Icc 0 S) (u v : ℝ × Space) :
    D.metric z u v =
      Einstein.BottomConstraints.ambient (D.cartesian e).n (D.cartesian e).g (spacetime z)
        (spacetime u) (spacetime v) := by
  rw [Einstein.BottomConstraints.ambient_apply,D.cartesian_g e (z := spacetime z) hz,form_eq,
    PhaseSlab.metric_slice]
  change _ = -(D.n (spacetime.symm (spacetime z)))^2 * (u.1 * v.1) +
    D.slice (spacetime.symm (spacetime z)) (spacePart (spacetime u)) (spacePart (spacetime v))
  rw [spacetime.symm_apply_apply,Einstein.spacetime_apply,Einstein.spacetime_apply,
    Einstein.spacePart_point,Einstein.spacePart_point,mul_assoc]

/-- The fields form a smooth normal metric over the closed interval which is vacuum inside. -/
theorem cartesian_geometry (hv : D.Vacuum) :
    Einstein.BottomConstraints.Data S univ (D.cartesian e).n (D.cartesian e).g := by
  have hn := extends_of D.space_lapse
  have hg := extends_of (f := symMatrix ∘ D.slice) fun z hz =>
    (D.space_slice z hz).postcomp hz isOpen_univ (mem_univ _) symMatrix_smooth.contDiffOn
  have hp : ∀ z ∈ domain S (univ : Set Space), 0 < (D.cartesian e).n z := fun z hz =>
    D.positive _ hz.1 _
  have hd : ∀ z ∈ domain S (univ : Set Space), ((D.cartesian e).g z).val.PosDef := fun z hz =>
    D.cartesian_definite e hz.1
  refine ⟨pos,isOpen_univ,hn,hg,hp,hd,fun z hz => ?_⟩
  have hi := Einstein.BottomConstraints.inside_subset (s := S) (U := (univ : Set Space))
  have ht : Chart.IsMetricOn
      (Einstein.BottomConstraints.ambient (D.cartesian e).n (D.cartesian e).g) (inside S univ) :=
    Einstein.BottomConstraints.ambient_metric
      (Einstein.BottomConstraints.inside_open S isOpen_univ)
      ((Registration.Scalar.smooth_of_germs hn).mono hi)
      ((Registration.Scalar.smooth_of_germs hg).mono hi)
      (fun z h => hp z (hi h)) (fun z h => hd z (hi h))
  have P : Chart.MetricPullbackOn spacetime D.metric
      (Einstein.BottomConstraints.ambient (D.cartesian e).n (D.cartesian e).g)
        (Ioo 0 S ×ˢ univ) (Ioo 0 S ×ˢ univ) (inside S univ) := by
    refine ⟨(D.interior_metric hv).1,ht,spacetime.contDiff.contDiffOn,
      (D.interior_metric hv).1.isOpen.uniqueDiffOn,Subset.rfl,fun z hz => mem_inside.mpr hz,
      spacetime.toLinearEquiv.finrank_eq,fun z hz u v => ?_⟩
    rw [spacetime.fderiv]
    exact D.cartesian_metric e (Ioo_subset_Icc_self hz.1) u v
  have hz' : spacetime.symm z ∈ Ioo 0 S ×ˢ (univ : Set Space) := ⟨hz.1,mem_univ _⟩
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have h := P.ricci_map hz' (spacetime.symm u) (spacetime.symm v)
  rw [spacetime.fderiv,(D.interior_metric hv).2 _ hz',spacetime.apply_symm_apply] at h
  simpa using h.symm

private theorem point_deriv (t : ℝ) (x : Space) :
    HasDerivAt (fun v => point v x) (axis (d := 4) 0) t := by
  rw [← Einstein.spacetime_time]
  exact spacetime.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private theorem point_maps (x : Space) :
    MapsTo (fun v => point v x) (Icc 0 S) (D.cartesian e).D :=
  fun _ hv => mem_domain.mpr ⟨hv,mem_univ _⟩

variable {D} in
/-- The second form of the fields is the second form of the product. -/
theorem cartesian_k (hv : D.Vacuum) (ht : t ∈ Icc 0 S) (x : Space) :
    (D.cartesian e).k t x = coefMatrix (D.k (t,x)) := by
  have hg := ((D.cartesian_geometry e hv).spatial_smooth.differentiableOn (by simp) _
    (D.point_maps e x ht)).hasFDerivWithinAt
  have h1 := hg.comp_hasDerivWithinAt t (point_deriv t x).hasDerivWithinAt (D.point_maps e x)
  ext i j
  have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (i,j) :
    EuclideanSpace ℝ (Fin 3 × Fin 3) →L[ℝ] ℝ).comp
      (entryMap 3)).hasFDerivAt.comp_hasDerivWithinAt t h1
  have h3 : HasDerivWithinAt (fun s => D.slice (s,x) (axis i) (axis j))
      ((fderivWithin ℝ (D.cartesian e).g (D.cartesian e).D (point t x) (axis 0)).val i j)
      (Icc 0 S) t := by
    refine h2.congr (fun s hs => ?_) ?_
    · exact (congrFun (congrFun (D.cartesian_spatial e hs x) i) j).symm
    · exact (congrFun (congrFun (D.cartesian_spatial e ht x) i) j).symm
  rw [coefMatrix_apply,D.second_eq (p := (t,x)) ht]
  change -(2 * (D.cartesian e).n (point t x))⁻¹ * _ = _
  rw [show (D.cartesian e).n (point t x) = D.n (t,x) from D.cartesian_lapse e t x,neg_mul,
    ← h3.derivWithin (uniqueDiffOn_Icc pos t ht)]
  rfl

variable {D} in
theorem cartesian_second (hv : D.Vacuum) (ht : t ∈ Icc 0 S) (x : Space) :
    D.k (t,x) = RicciCoordinates.form ((D.cartesian e).k t x) :=
  (form_eq _).symm.trans (congrArg _ (cartesian_k e hv ht x).symm)

/-- The time derivative of the lapse. -/
theorem cartesian_dt (ht : t ∈ Icc 0 S) (x : Space) :
    (D.cartesian e).dt t x = derivWithin (fun s => D.n (s,x)) (Icc 0 S) t := by
  have hn := extends_of D.space_lapse
  have hg := ((Registration.Scalar.smooth_of_germs hn).differentiableOn (by simp) _
    (D.point_maps e x ht)).hasFDerivWithinAt
  have h1 := hg.comp_hasDerivWithinAt t (point_deriv t x).hasDerivWithinAt (D.point_maps e x)
  have h2 : HasDerivWithinAt (fun s => D.n (s,x)) ((D.cartesian e).dt t x) (Icc 0 S) t :=
    h1.congr (fun s _ => (D.cartesian_lapse e s x).symm) (D.cartesian_lapse e t x).symm
  exact (h2.derivWithin (uniqueDiffOn_Icc pos t ht)).symm

/-- `Tn = n⁻¹∂_tn`. -/
theorem cartesian_normalLapse (ht : t ∈ Icc 0 S) (x : Space) :
    (D.cartesian e).normalLapse t x = D.rate (t,x) D.n := by
  rw [Exterior.Fields.normalLapse,D.cartesian_dt e ht,D.cartesian_lapse]
  rfl

variable {D} in
/-- The mean curvature is the metric trace of the coefficients of the second form. -/
theorem cartesian_trace (hv : D.Vacuum) (ht : t ∈ Icc 0 S) (x : Space) :
    Einstein.ConstraintFields.trace ((D.cartesian e).spatial t) ((D.cartesian e).k t) x =
      D.mean (t,x) := by
  let F := D.slice (t,x)
  have hs : ∀ v w, F v w = F w v := D.space_symm ht x
  have hi : F.IsInvertible := by
    have h := RicciCoordinates.form_invertible (D.coef_definite ht x).det_pos.ne'
    rwa [form_eq] at h
  have hg : Chart.IsMetricOn (fun _ : Space => F) univ :=
    ⟨isOpen_univ,contDiffOn_const,fun _ _ => hs,fun _ _ => hi⟩
  have hG : Chart.gram F (RicciCoordinates.basis 3) = coefMatrix F := by
    ext i j
    rw [Chart.gram_apply,RicciCoordinates.basis_apply,RicciCoordinates.basis_apply]
    rfl
  rw [mean,Chart.traceL_eq_sum _ (RicciCoordinates.basis 3),Einstein.ConstraintFields.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hg.coord_inverse_gram (mem_univ x) (RicciCoordinates.basis 3)
    (((D.slice (t,x)).inverse.comp (D.k (t,x))) (RicciCoordinates.basis 3 i)) i
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hG,D.cartesian_spatial e ht,cartesian_k e hv ht]
  refine congrArg _ ?_
  change _ = F (F.inverse (D.k (t,x) (RicciCoordinates.basis 3 i))) _
  rw [hi.self_apply_inverse,RicciCoordinates.basis_apply,RicciCoordinates.basis_apply]
  rfl

end Curvature.Optical.AngularGeometry.NormalSlab
