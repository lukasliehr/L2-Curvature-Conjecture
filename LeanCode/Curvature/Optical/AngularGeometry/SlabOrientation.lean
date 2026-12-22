import Curvature.Optical.AngularGeometry.SlabCov
import Curvature.Optical.ClosedData.Volume.Basis

/-!
# Orientation and volume form on the slab

For `st:fm114-1:geometry`. A spacetime orientation of the slab is given by local product charts
with positive coordinate frames, up to the included endpoints. In an arbitrary product chart the
normalized volume form is, near each point, the metric density times the coordinate determinant,
up to a constant sign. It is therefore smooth up to the endpoints.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Atlas (coordinateBasis differential)
open Chart (Form Lin)
open ClosedData (coords)
open NormalFoliation.OrientedVolume (timeFirst PositiveAtlas spatial spatial_orientation
  timeFirst_orientation coordinate_det)
open Slab (side coord)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- The spacetime metric as an isomorphism onto the dual space. -/
def flat (D : NormalSlab J E M) (p : ℝ × M) : (ℝ × E) ≃ₗ[ℝ] Dual ℝ (ℝ × E) := by
  classical
  exact if h : (D.metric p).toBilinForm.Nondegenerate then (D.metric p).toBilinForm.toDual h
    else (finBasis ℝ (ℝ × E)).toDualEquiv

/-- A spacetime orientation of the slab. Near each point the coordinate frames of a product chart,
with the time direction first, are positive. -/
structure Oriented (D : NormalSlab J E M) where
  basis : Basis (Fin 3) ℝ E
  fibre : ℝ × M → Orientation ℝ (ℝ × E) Slot
  local_positive : ∀ p : ℝ × M, p.1 ∈ J.carrier → ∃ (χ : OpenPartialHomeomorph M E)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M), p.2 ∈ χ.source ∧ ∀ᶠ q in 𝓝[J.carrier ×ˢ univ] p,
      ∃ hq : q.2 ∈ χ.source, (timeFirst (coordinateBasis hχ hq basis)).orientation = fibre q

/-- An orientation of the leaf gives the time-first orientation of the slab. -/
def Oriented.ofAtlas (D : NormalSlab J E M) (b : Basis (Fin 3) ℝ E) (a : PositiveAtlas E M) :
    D.Oriented where
  basis := b
  fibre p := (timeFirst (spatial b a p.2)).orientation
  local_positive p _ := by
    obtain ⟨χ,hχ,hx⟩ := a.cover p.2
    refine ⟨χ,a.smooth _ hχ,hx,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((χ.open_source.preimage continuous_snd).mem_nhds hx)]
      with q hq
    exact ⟨hq,timeFirst_orientation _ _ (spatial_orientation b a hχ hq)⟩

/-- The normalized volume form of the oriented slab. -/
def volume (D : NormalSlab J E M) (o : D.Oriented) (p : ℝ × M) :
    AlternatingMap ℝ (ℝ × E) ℝ Slot := Bel.volume (D.flat p) (o.fibre p)

variable [IsManifold 𝓘(ℝ,E) ∞ M] {D : NormalSlab J E M} {p : ℝ × M}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem flat_apply [IsManifold 𝓘(ℝ,E) ∞ M] (hp : p.1 ∈ J.carrier) (X Y : ℝ × E) :
    D.flat p X Y = D.metric p X Y := by
  have hi : (D.metric p).IsInvertible := by
    have h := D.metricIn_invertible (z := coords (preferred p) p)
      ⟨hp,(preferred p).map_source (preferred_source p)⟩ (preferred_atlas p)
    have he : D.metricIn (preferred p) (coords (preferred p) p) = D.metric p :=
      ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => by
        have h := D.metricIn_frame (preferred_atlas p) (preferred_source p) X Y
        rwa [frame_preferred,frame_preferred] at h
    rwa [he] at h
  have hn : (D.metric p).toBilinForm.Nondegenerate :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (B := (D.metric p).toBilinForm)
      (finBasis ℝ (ℝ × E))).mpr (Chart.gram_det_ne_zero hi _)
  rw [flat,dif_pos hn]
  rfl

theorem flat_form (hp : p.1 ∈ J.carrier) :
    (D.flat p).toLinearMap = (D.metric p).toBilinForm :=
  LinearMap.ext fun X => LinearMap.ext fun Y => flat_apply hp X Y

/-- The metric density of the coordinate frame of a product chart. -/
def density (D : NormalSlab J E M) (b : Basis (Fin 3) ℝ E) (χ : OpenPartialHomeomorph M E)
    (z : ℝ × E) : ℝ :=
  √|(Chart.gram (D.metricIn χ z) (timeFirst b)).det|

variable {χ : OpenPartialHomeomorph M E}

/-- The metric volumes of two bases differ by the sign of the determinant. -/
private theorem volume_sign {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V ≃ₗ[ℝ] Dual ℝ V)
    (b c : Basis Slot ℝ V) :
    Bel.volumeIn L b = (b.det c / |b.det c|) • Bel.volumeIn L c := by
  have hr : b.det c ≠ 0 := (b.isUnit_det c).ne_zero
  have hm := congrArg Matrix.det (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c L.toLinearMap)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,← Basis.det_apply] at hm
  rw [Bel.volumeIn,Bel.volumeIn,← hm,show ∀ x y : ℝ, x * y * x = x^2 * y from fun x y => by ring,
    abs_mul,abs_of_nonneg (sq_nonneg (b.det c)),Real.sqrt_mul (sq_nonneg (b.det c)),
    Real.sqrt_sq_eq_abs]
  conv_lhs => rw [b.det.eq_smul_basis_det c]
  rw [smul_smul,smul_smul]
  congr 1
  field_simp

/-- The coordinate frame of a product chart at a point, with the time direction first. -/
private def chartBasis (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hx : p.2 ∈ χ.source)
    (b : Basis (Fin 3) ℝ E) : Basis Slot ℝ (ℝ × E) := timeFirst (coordinateBasis hχ hx b)

/-- The metric volume of the coordinate frame of a chart. -/
private theorem volume_chart (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hp : p.1 ∈ J.carrier)
    (hx : p.2 ∈ χ.source) (b : Basis (Fin 3) ℝ E) (v : Slot → ℝ × E) :
    Bel.volumeIn (D.flat p) (chartBasis hχ hx b) v =
      D.density b χ (coords χ p) * (timeFirst b).det (frame χ p ∘ v) := by
  let L : (ℝ × E) ≃ₗ[ℝ] ℝ × E :=
    (LinearEquiv.refl ℝ ℝ).prodCongr (differential hχ hx).toLinearEquiv
  have hb : (timeFirst b).map L.symm = chartBasis hχ hx b :=
    ClosedData.map_timeFirst _ b
  have h := ClosedData.volume_map (D.flat p) L (timeFirst b) rfl
    (fun X Y => D.metricIn χ (coords χ p) X Y) (fun X Y => by
      rw [flat_apply hp]
      exact (D.metricIn_frame hχ hx X Y).symm) v
  rw [Bel.volume_eq (D.flat p) rfl,hb] at h
  refine h.trans ?_
  congr 3
  exact congrArg Matrix.det (Matrix.ext fun i j =>
    (Chart.gram_apply (D.metricIn χ (coords χ p)) (timeFirst b) i j).symm)

/-- Near each point the volume form in a chart is the metric density times the coordinate
determinant, up to a constant sign. -/
theorem volume_near (o : D.Oriented) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hp : p.1 ∈ J.carrier)
    (hx : p.2 ∈ χ.source) : ∃ s : ℝ, ∀ᶠ q in 𝓝[J.carrier ×ˢ univ] p, ∀ v : Slot → ℝ × E,
      D.volume o q v = s * (D.density o.basis χ (coords χ q) *
        (timeFirst o.basis).det (frame χ q ∘ v)) := by
  obtain ⟨ξ,hξ,hy,h⟩ := o.local_positive p hp
  let r : ℝ × M → ℝ := fun q => (fderiv ℝ (ξ ∘ χ.symm) (χ q.2)).det
  have hz : χ p.2 ∈ χ.target ∩ χ.symm ⁻¹' ξ.source := Slab.overlap hx hy
  have hr₀ : r p ≠ 0 := by
    rw [show r p = _ from (coordinate_det o.basis hχ hx hξ hy).symm]
    exact ((coordinateBasis hξ hy o.basis).isUnit_det _).ne_zero
  have hc : ContinuousAt r p := by
    have h₁ : ContinuousAt (fun y => fderiv ℝ (ξ ∘ χ.symm) y) (χ p.2) :=
      ((Slab.transition hχ hξ).continuousOn_fderiv_of_isOpen
        (χ.isOpen_inter_preimage_symm ξ.open_source) (by simp)).continuousAt
        ((χ.isOpen_inter_preimage_symm ξ.open_source).mem_nhds hz)
    have h₂ : ContinuousAt (fun q : ℝ × M => χ q.2) p :=
      (χ.continuousAt hx).comp continuousAt_snd
    exact ContinuousLinearMap.continuous_det.continuousAt.comp
      (ContinuousAt.comp (f := fun q : ℝ × M => χ q.2) h₁ h₂)
  have hs : ∀ᶠ q in 𝓝 p, 0 < r q * r p :=
    (hc.mul continuousAt_const).eventually (lt_mem_nhds (mul_self_pos.mpr hr₀))
  refine ⟨r p / |r p|,?_⟩
  filter_upwards [h,mem_nhdsWithin_of_mem_nhds hs,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((χ.open_source.preimage continuous_snd).mem_nhds hx)]
    with q ⟨hy',ho⟩ hsq hq hx' v
  have hd : (chartBasis hξ hy' o.basis).det (chartBasis hχ hx' o.basis) = r q :=
    (NormalFoliation.OrientedVolume.det_timeFirst _ _).trans (coordinate_det o.basis hχ hx' hξ hy')
  have he : r q / |r q| = r p / |r p| := by
    rcases lt_or_gt_of_ne hr₀ with h₀ | h₀
    · have hq' : r q < 0 := by nlinarith
      rw [abs_of_neg h₀,abs_of_neg hq',div_neg,div_neg,div_self h₀.ne,div_self hq'.ne]
    · have hq' : 0 < r q := by nlinarith
      rw [abs_of_pos h₀,abs_of_pos hq',div_self h₀.ne',div_self hq'.ne']
  have ho' : (chartBasis hξ hy' o.basis).orientation = o.fibre q := ho
  rw [volume,Bel.volume_eq (D.flat q) ho',volume_sign (D.flat q) _ (chartBasis hχ hx' o.basis),
    AlternatingMap.smul_apply,smul_eq_mul,hd,he,volume_chart hχ hq.1 hx']

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The density of a chart is smooth up to the endpoints. -/
theorem smooth_density (b : Basis (Fin 3) ℝ E) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContDiffOn ℝ ∞ (D.density b χ) (region J χ) := by
  have hg : ContDiffOn ℝ ∞ (fun z => (Chart.gram (D.metricIn χ z) (timeFirst b)).det)
      (region J χ) := by
    simp only [Matrix.det_apply,Chart.gram_apply]
    have hm : ContDiffOn ℝ ∞ (D.metricIn χ) (region J χ) :=
      (D.chart hχ (isOpen_univ (X := ℝ))).smooth_g
    refine ContDiffOn.sum fun σ _ => ContDiffOn.const_smul _ (contDiffOn_prod fun i _ => ?_)
    exact (hm.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  intro z hz
  have hz' : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target := ⟨hz.1.1,hz.2.2⟩
  have hn := Chart.gram_det_ne_zero (D.metricIn_invertible hz' hχ) (timeFirst b)
  have ha : ContDiffAt ℝ ∞ (fun x : ℝ => √|x|) (Chart.gram (D.metricIn χ z) (timeFirst b)).det :=
    (contDiffAt_abs hn).sqrt (abs_ne_zero.mpr hn)
  exact ContDiffAt.comp_contDiffWithinAt (g := fun x : ℝ => √|x|)
    (f := fun z => (Chart.gram (D.metricIn χ z) (timeFirst b)).det) z ha (hg z hz)

end Curvature.Optical.AngularGeometry.NormalSlab
