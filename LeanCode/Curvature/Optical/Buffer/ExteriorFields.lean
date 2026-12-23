import Curvature.Einstein.BottomConstraints.Block
import Curvature.Exterior.Input
import Curvature.Optical.Buffer.Product
import Curvature.Optical.PhaseSlab.SecondForm

/-!
# The Cartesian fields of a buffer slab

For `st:fm093-2:prepared-buffer` (4). The lapse and the metric coefficients of a buffer slab in the
normal labels are fields in the sense of `st:fm094-1:coefficient-input` on the same closed slab.
Vacuum passes through the linear identification of time and space with four Cartesian coordinates.
The second form of these fields is the one of the slab, one sided at the caps.
-/

open Filter Set Manifold IsManifold Module Matrix
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open Einstein (Sym symmetric point spacetime spacePart entryMap)
open Einstein.BottomConstraints (domain inside mem_domain mem_inside ambient)
open Sobolev (axis)

theorem coefMatrix_apply (F : Form Space) (i j : Fin 3) :
    coefMatrix F i j = F (axis i) (axis j) := rfl

theorem coefMatrix_symm {F : Form Space} (h : ∀ v w, F v w = F w v) : (coefMatrix F).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => h _ _

/-- The two matrix forms of the project agree. -/
theorem form_eq (F : Form Space) : RicciCoordinates.form (coefMatrix F) = F := form_coef F

theorem quadratic_coef (F : Form Space) (v : Space) :
    v.ofLp ⬝ᵥ coefMatrix F *ᵥ v.ofLp = F v v := by
  rw [← NormalData.bilinear_eq,← NormalizedPhase.form_apply,form_coef]

/-- The symmetric part of the coefficient matrix. -/
def symMatrix : Form Space →ₗ[ℝ] Sym 3 where
  toFun F := symmetric ((1/2:ℝ) • (coefMatrix F + (coefMatrix F)ᵀ))
    ((Matrix.isSymm_add_transpose_self _).smul _)
  map_add' F H := Subtype.ext (by
    change (1/2:ℝ) • (coefMatrix (F + H) + (coefMatrix (F + H))ᵀ) = (1/2:ℝ) • _ + (1/2:ℝ) • _
    rw [show coefMatrix (F + H) = coefMatrix F + coefMatrix H from rfl,Matrix.transpose_add]
    module)
  map_smul' c F := Subtype.ext (by
    change (1/2:ℝ) • (coefMatrix (c • F) + (coefMatrix (c • F))ᵀ) = c • (1/2:ℝ) • _
    rw [show coefMatrix (c • F) = c • coefMatrix F from rfl,Matrix.transpose_smul]
    module)

theorem symMatrix_val {F : Form Space} (h : ∀ v w, F v w = F w v) :
    (symMatrix F).val = coefMatrix F := by
  change (1/2:ℝ) • (coefMatrix F + (coefMatrix F)ᵀ) = _
  rw [(coefMatrix_symm h).eq]
  module

theorem symMatrix_smooth : ContDiff ℝ ∞ symMatrix :=
  (LinearMap.toContinuousLinearMap symMatrix).contDiff

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) (e : ℕ → ℝ)

/-- The lapse and the metric coefficients of the slab in four Cartesian coordinates, together with
an envelope. -/
def fields : Exterior.Fields where
  S := S
  n := B.slab.n ∘ spacetime.symm
  g := symMatrix ∘ B.slab.slice ∘ spacetime.symm
  e := e

variable {t : ℝ}

theorem fields_lapse (t : ℝ) (x : Space) : (B.fields e).lapse t x = B.slab.n (t,x) :=
  congrArg B.slab.n (spacetime.symm_apply_apply (t,x))

theorem fields_g {z : Einstein.X} (hz : z 0 ∈ Icc 0 S) :
    ((B.fields e).g z).val = coefMatrix (B.slab.slice (spacetime.symm z)) :=
  symMatrix_val fun v w => B.slice_symm hz _ v w

theorem fields_spatial (ht : t ∈ Icc 0 S) (x : Space) :
    (B.fields e).spatial t x = coefMatrix (B.slab.slice (t,x)) :=
  (B.fields_g e (z := point t x) ht).trans
    (congrArg (fun p => coefMatrix (B.slab.slice p)) (spacetime.symm_apply_apply (t,x)))

private theorem extends_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × Space → F} (hf : Slab.Smooth (Icc 0 S) f) :
    ∀ z ∈ domain S univ, Coarea.ExtendsAt ∞ (domain S univ) z (f ∘ spacetime.symm) := by
  intro z hz
  obtain ⟨U,g,ho,hu,hg,he⟩ := (hf (spacetime.symm z) ⟨hz.1,mem_univ _⟩).open_extension
  exact ⟨g ∘ spacetime.symm,spacetime.symm ⁻¹' U,ho.preimage spacetime.symm.continuous,hu,
    hg.comp spacetime.symm.contDiff.contDiffOn (mapsTo_preimage _ _),
    fun y hy => he ⟨⟨hy.1.1,mem_univ _⟩,hy.2⟩⟩

theorem fields_definite {z : Einstein.X} (hz : z 0 ∈ Icc 0 S) :
    ((B.fields e).g z).val.PosDef := by
  rw [B.fields_g e hz]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr
    (coefMatrix_symm fun v w => B.slice_symm hz _ v w)) fun v hv => ?_
  rw [star_trivial]
  refine lt_of_lt_of_eq ?_ (quadratic_coef _ (WithLp.toLp 2 v)).symm
  exact (B.slab.riemannian (z 0) hz).positive _ _ fun h => hv (congrArg WithLp.ofLp h)

/-- The slab metric is smooth on the open time interior and its Ricci form vanishes there. -/
theorem interior_metric : Chart.IsMetricOn B.slab.metric (Ioo 0 S ×ˢ univ) ∧
    ∀ z ∈ Ioo 0 S ×ˢ (univ : Set Space), Chart.ricci B.slab.metric z = 0 := by
  let P := B.slab.chart (chart_mem_maximalAtlas (I := 𝓘(ℝ,Space)) (n := ∞) (0:Space))
    (isOpen_univ (X := ℝ))
  have hg : P.g = B.slab.metric := B.slab.metricIn_space 0
  have hK : ∀ z ∈ Ioo 0 S ×ˢ (univ : Set Space), z ∈ P.toPatch.K := fun z hz =>
    mem_patchK.mpr ⟨Ioo_subset_Icc_self hz.1,mem_univ _⟩
  rw [← hg]
  refine ⟨⟨isOpen_Ioo.prod isOpen_univ,P.smooth_g.mono hK,fun z hz => P.symm z (hK z hz),
    fun z hz => P.invertible z (hK z hz)⟩,fun z hz => ?_⟩
  refine chart_ricci B.vacuum _ _ z ⟨?_,mem_univ _,mem_univ _⟩
  change z ∈ interior (Icc 0 S ×ˢ univ)
  rw [interior_prod_eq,interior_Icc,interior_univ]
  exact hz

/-- The metric of the fields is the slab metric in four Cartesian coordinates. -/
theorem fields_metric {z : ℝ × Space} (hz : z.1 ∈ Icc 0 S) (u v : ℝ × Space) :
    B.slab.metric z u v =
      ambient (B.fields e).n (B.fields e).g (spacetime z) (spacetime u) (spacetime v) := by
  rw [Einstein.BottomConstraints.ambient_apply,B.fields_g e (z := spacetime z) hz,form_eq,
    PhaseSlab.metric_slice]
  change _ = -(B.slab.n (spacetime.symm (spacetime z)))^2 * (u.1 * v.1) +
    B.slab.slice (spacetime.symm (spacetime z)) (spacePart (spacetime u)) (spacePart (spacetime v))
  rw [spacetime.symm_apply_apply,Einstein.spacetime_apply,Einstein.spacetime_apply,
    Einstein.spacePart_point,Einstein.spacePart_point,mul_assoc]

/-- The fields form a smooth normal metric over the closed interval which is vacuum inside. -/
theorem fields_geometry :
    Einstein.BottomConstraints.Data S univ (B.fields e).n (B.fields e).g := by
  have hn := extends_of B.lapse_smooth
  have hg := extends_of (f := symMatrix ∘ B.slab.slice) fun z hz =>
    (B.slice_smooth z hz).postcomp hz isOpen_univ (mem_univ _) symMatrix_smooth.contDiffOn
  have hp : ∀ z ∈ domain S (univ : Set Space), 0 < (B.fields e).n z := fun z hz =>
    B.slab.positive _ hz.1 _
  have hd : ∀ z ∈ domain S (univ : Set Space), ((B.fields e).g z).val.PosDef := fun z hz =>
    B.fields_definite e hz.1
  refine ⟨B.pos,isOpen_univ,hn,hg,hp,hd,fun z hz => ?_⟩
  have hi := Einstein.BottomConstraints.inside_subset (s := S) (U := (univ : Set Space))
  have ht : Chart.IsMetricOn (ambient (B.fields e).n (B.fields e).g) (inside S univ) :=
    Einstein.BottomConstraints.ambient_metric
      (Einstein.BottomConstraints.inside_open S isOpen_univ)
      ((Registration.Scalar.smooth_of_germs hn).mono hi)
      ((Registration.Scalar.smooth_of_germs hg).mono hi)
      (fun z h => hp z (hi h)) (fun z h => hd z (hi h))
  have P : Chart.MetricPullbackOn spacetime B.slab.metric
      (ambient (B.fields e).n (B.fields e).g) (Ioo 0 S ×ˢ univ) (Ioo 0 S ×ˢ univ)
        (inside S univ) := by
    refine ⟨B.interior_metric.1,ht,spacetime.contDiff.contDiffOn,
      B.interior_metric.1.isOpen.uniqueDiffOn,Subset.rfl,fun z hz => mem_inside.mpr hz,
      spacetime.toLinearEquiv.finrank_eq,fun z hz u v => ?_⟩
    rw [spacetime.fderiv]
    exact B.fields_metric e (Ioo_subset_Icc_self hz.1) u v
  have hz' : spacetime.symm z ∈ Ioo 0 S ×ˢ (univ : Set Space) := ⟨hz.1,mem_univ _⟩
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have h := P.ricci_map hz' (spacetime.symm u) (spacetime.symm v)
  rw [spacetime.fderiv,B.interior_metric.2 _ hz',spacetime.apply_symm_apply] at h
  simpa using h.symm

private theorem point_deriv (t : ℝ) (x : Space) :
    HasDerivAt (fun v => point v x) (axis (d := 4) 0) t := by
  rw [← Einstein.spacetime_time]
  exact spacetime.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private theorem point_maps (x : Space) :
    MapsTo (fun v => point v x) (Icc 0 S) (B.fields e).D :=
  fun _ hv => mem_domain.mpr ⟨hv,mem_univ _⟩

/-- The second form of the fields is the second form of the slab. -/
theorem fields_k (ht : t ∈ Icc 0 S) (x : Space) :
    (B.fields e).k t x = coefMatrix (B.slab.k (t,x)) := by
  have hg := ((B.fields_geometry e).spatial_smooth.differentiableOn (by simp) _
    (B.point_maps e x ht)).hasFDerivWithinAt
  have h1 := hg.comp_hasDerivWithinAt t (point_deriv t x).hasDerivWithinAt (B.point_maps e x)
  ext i j
  have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (i,j) :
    EuclideanSpace ℝ (Fin 3 × Fin 3) →L[ℝ] ℝ).comp
      (entryMap 3)).hasFDerivAt.comp_hasDerivWithinAt t h1
  have h3 : HasDerivWithinAt (fun s => B.slab.slice (s,x) (axis i) (axis j))
      ((fderivWithin ℝ (B.fields e).g (B.fields e).D (point t x) (axis 0)).val i j)
      (Icc 0 S) t := by
    refine h2.congr (fun s hs => ?_) ?_
    · exact (congrFun (congrFun (B.fields_spatial e hs x) i) j).symm
    · exact (congrFun (congrFun (B.fields_spatial e ht x) i) j).symm
  rw [coefMatrix_apply,B.slab.second_eq (p := (t,x)) ht]
  change -(2 * (B.fields e).n (point t x))⁻¹ * _ = _
  rw [show (B.fields e).n (point t x) = B.slab.n (t,x) from B.fields_lapse e t x,neg_mul,
    ← h3.derivWithin (uniqueDiffOn_Icc B.pos t ht)]
  rfl

/-- The time derivative of the lapse. -/
theorem fields_dt (ht : t ∈ Icc 0 S) (x : Space) :
    (B.fields e).dt t x = derivWithin (fun s => B.slab.n (s,x)) (Icc 0 S) t := by
  have hg := ((B.fields_geometry e).lapse_smooth.differentiableOn (by simp) _
    (B.point_maps e x ht)).hasFDerivWithinAt
  have h1 := hg.comp_hasDerivWithinAt t (point_deriv t x).hasDerivWithinAt (B.point_maps e x)
  have h2 : HasDerivWithinAt (fun s => B.slab.n (s,x)) ((B.fields e).dt t x) (Icc 0 S) t :=
    h1.congr (fun s _ => (B.fields_lapse e s x).symm) (B.fields_lapse e t x).symm
  exact (h2.derivWithin (uniqueDiffOn_Icc B.pos t ht)).symm

/-- `Tn = n⁻¹∂_tn`. -/
theorem fields_normalLapse (ht : t ∈ Icc 0 S) (x : Space) :
    (B.fields e).normalLapse t x = B.slab.rate (t,x) B.slab.n := by
  rw [Exterior.Fields.normalLapse,B.fields_dt e ht,B.fields_lapse]
  rfl

end BufferSlab
end Curvature.Optical.Buffer
