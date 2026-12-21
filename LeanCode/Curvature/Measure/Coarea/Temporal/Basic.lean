import Curvature.Geometry.Clock
import Curvature.Geometry.Current.Scalar
import Curvature.Geometry.ObserverTensor
import Curvature.Geometry.Time.Basic
import Curvature.Measure.ChartDensity.Induced
import Curvature.Measure.ChartDensity.Volume

/-!
# Temporal slabs and their individual fibres

In `st:coarea:temporal-slab` a slice is specified by a manifold and
an embedding onto the entire level set. The slice may be empty.
The ambient clock is C¹, including on the time faces, and the individual
embedding maps are smooth. No regularity in the slice parameter is assumed.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M]

local notation "S" => 𝓘(ℝ,V)
local notation "R" => 𝓘(ℝ,ℝ)

structure TemporalSlab (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (g : BilinearField I M) (J : Time.Domain) (t : M → ℝ)
    (P : J → Type*) [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    (j : ∀ r, P r → M) : Prop where
  dimension : finrank ℝ E = 4
  spatial : finrank ℝ V = 3
  metric : IsLorentzian I g
  clock : ContMDiff I R 1 t
  timelike : ∀ p, clockSquare I g t p < 0
  values : ∀ p, t p ∈ J.carrier
  interior : ∀ p, I.IsInteriorPoint p ↔ t p ∈ _root_.interior J.carrier
  levels : ∀ r, range (j r) = {p | t p = (r : ℝ)}
  embedding : ∀ r, Topology.IsEmbedding (j r)
  smooth : ∀ r, ContMDiff S I ∞ (j r)
  immersion : ∀ r x, Function.Injective (mfderiv S I (j r) x)

namespace TemporalSlab

variable {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)

include h

theorem level (r : J) (x : P r) : t (j r x) = (r : ℝ) :=
  show j r x ∈ {p | t p = (r : ℝ)} from h.levels r ▸ mem_range_self x

theorem lapse_pos (p : M) : 0 < lapse I g t p := Curvature.lapse_pos (h.timelike p)

theorem unit (p : M) : g p (normal I g t p) (normal I g t p) = -1 :=
  normal_unit (h.timelike p)

omit h in
theorem finite_endpoints (J : Time.Domain) :
    (J.carrier \ _root_.interior J.carrier).Finite := by
  refine (finite_singleton (sSup J.carrier) |>.insert (sInf J.carrier)).subset ?_
  intro r hr
  by_cases hl : ∀ a ∈ J.carrier, r ≤ a
  · exact Or.inl (IsLeast.csInf_eq (show IsLeast J.carrier r from ⟨hr.1,fun _ ha => hl _ ha⟩)).symm
  by_cases hu : ∀ b ∈ J.carrier, b ≤ r
  · exact Or.inr (IsGreatest.csSup_eq
      (show IsGreatest J.carrier r from ⟨hr.1,fun _ hb => hu _ hb⟩)).symm
  push Not at hl hu
  obtain ⟨a,ha,har⟩ := hl
  obtain ⟨b,hb,hrb⟩ := hu
  exact False.elim (hr.2 (interior_maximal (Ioo_subset_Icc_self.trans
    (J.connected.out ha hb)) isOpen_Ioo ⟨har,hrb⟩))

theorem boundary (p : M) : I.IsBoundaryPoint p ↔ t p ∈ J.carrier \ _root_.interior J.carrier := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,h.interior]
  exact ⟨fun hp => ⟨h.values p,hp⟩,fun hp => hp.2⟩

theorem level_open_in_boundary (r : J) :
    IsOpen ((Subtype.val : I.boundary M → M) ⁻¹' range (j r)) := by
  let D := (J.carrier \ _root_.interior J.carrier) \ {r.val}
  have he : (Subtype.val : I.boundary M → M) ⁻¹' range (j r) =
      (fun p : I.boundary M => t p.val) ⁻¹' Dᶜ := by
    ext p
    have hp := (h.boundary p.val).mp p.property
    rw [h.levels]
    simp [D,hp.1,hp.2]
  rw [he]
  exact ((finite_endpoints J).sdiff.isClosed.isOpen_compl).preimage
    (h.clock.continuous.comp continuous_subtype_val)

variable [IsManifold I ∞ M]

theorem clockSquare_continuous : Continuous (clockSquare I g t) := by
  letI := FiniteDimensional.complete ℝ E
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let X := extChartAt I p
  let D := fderivWithin ℝ (t ∘ X.symm) X.target
  obtain ⟨G,U,A⟩ := h.metric.toSmoothMetric.local_extension p p (mem_extChartAt_source p)
  let Y := fun y => (G y).inverse (D y)
  let f := fun y => G y (Y y) (Y y)
  have hc : ContDiffOn ℝ 1 (t ∘ X.symm) X.target :=
    contMDiffOn_iff_contDiffOn.mp (h.clock.comp_contMDiffOn (contMDiffOn_extChartAt_symm _))
  have hd : ContinuousOn D X.target :=
    hc.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target _) le_rfl
  have hy : ContinuousOn Y (X.target ∩ U) :=
    (A.metric.smooth_inverse.continuousOn.mono inter_subset_right).clm_apply
      (hd.mono inter_subset_left)
  have hf : ContinuousOn f (X.target ∩ U) :=
    ((A.metric.smooth.continuousOn.mono inter_subset_right).clm_apply hy).clm_apply hy
  have hx : ContinuousOn X X.source := continuousOn_extChartAt _
  have hs : X.source ∩ X ⁻¹' U ∈ 𝓝 p :=
    (hx.isOpen_inter_preimage (isOpen_extChartAt_source _) A.metric.isOpen).mem_nhds
      ⟨A.source,A.mem⟩
  have hfc := hf.comp (hx.mono (inter_subset_left (t := X ⁻¹' U)))
    (fun z hz => ⟨X.map_source hz.1,hz.2⟩)
  apply (hfc.continuousAt hs).congr
  filter_upwards [hs] with z hz
  have he : mvfderiv I t z = (D (X z)).comp (chartD I p z) := by
    ext u
    exact (Current.scalar_entry_deriv_at (h.clock.mdifferentiable one_ne_zero z) hz.1 u).symm
  have hg : chartD I p z (gradient I g t z) = Y (X z) := by
    rw [gradient, he]
    exact h.metric.toSmoothMetric.inverse_map
      (show MetricRepresentative I g p z G U from ⟨hz.1,hz.2,A.metric,A.agrees⟩) _
  change G (X z) (Y (X z)) (Y (X z)) = _
  rw [← hg]
  exact A.eval hz.1 hz.2 _ _

theorem lapse_continuous : Continuous (lapse I g t) :=
  h.clockSquare_continuous.neg.sqrt.inv₀
    (fun p => (Real.sqrt_pos.mpr (neg_pos.mpr (h.timelike p))).ne')


theorem dt_surjective (p : M) : Function.Surjective (mvfderiv I t p) := by
  intro r
  exact ⟨r • normalVelocity I g t p, by
    rw [map_smul,h.metric.toSmoothMetric.normalVelocity_clock (h.timelike p),smul_eq_mul,mul_one]⟩

theorem spatial_positive {p : M} {u : TangentSpace I p}
    (hu : mvfderiv I t p u = 0) (hn : u ≠ 0) : 0 < g p u u := by
  have H := h.metric.observer_positive (h.unit p) hn
  rw [Observer.form_apply] at H
  change 0 < g p u u + 2 * g p u (normal I g t p) * g p u (normal I g t p) at H
  rwa [h.metric.symm p u (normal I g t p),h.metric.toSmoothMetric.normal_orthogonal hu,
    mul_zero,add_zero] at H

omit [IsManifold I ∞ M] in
theorem dt_slice (r : J) (x : P r) (u : TangentSpace S x) :
    mvfderiv I t (j r x) (mfderiv S I (j r) x u) = 0 := by
  have he : t ∘ j r = fun _ => (r : ℝ) := funext (h.level r)
  have hc := mfderiv_comp x (h.clock.mdifferentiable one_ne_zero (j r x))
    ((h.smooth r).mdifferentiable (by simp) x)
  rw [he,mfderiv_const] at hc
  exact (DFunLike.congr_fun hc u).symm

variable [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

omit [FiniteDimensional ℝ V] in
theorem tangent_eq_ker (r : J) (x : P r) :
    LinearMap.range (mfderiv S I (j r) x).toLinearMap =
      LinearMap.ker (mvfderiv I t (j r x)).toLinearMap := by
  let L := (mvfderiv I t (j r x)).toLinearMap
  letI := tangent_finite I (j r x)
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u,rfl⟩
    exact h.dt_slice r x u
  · have H := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from h.dt_surjective _),
      finrank_top,finrank_self,tangent_finrank,h.dimension] at H
    rw [LinearMap.finrank_range_of_inj (h.immersion r x),tangent_finrank,h.spatial]
    change finrank ℝ (LinearMap.ker L) ≤ 3
    omega

omit [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
theorem slice_positive (r : J) (x : P r) (u : TangentSpace S x) (hu : u ≠ 0) :
    0 < inducedField S I (j r) g x u u :=
  h.spatial_positive (h.dt_slice r x u) ((map_ne_zero_iff _ (h.immersion r x)).mpr hu)

theorem slice_metric (r : J) : IsRiemannian S (inducedField S I (j r) g) := by
  refine ⟨smooth_inducedField h.metric.toSmoothMetric
    ((h.smooth r).mdifferentiable (by simp)) (chartExtensions_of_smooth (h.smooth r)) ?_,
    h.slice_positive r⟩
  intro x u v huv
  by_contra hn
  have hp := h.slice_positive r x (u - v) (sub_ne_zero.mpr hn)
  rw [map_sub (inducedField S I (j r) g x),huv,sub_self,zero_apply] at hp
  exact lt_irrefl _ hp

end TemporalSlab
end Curvature.Coarea
