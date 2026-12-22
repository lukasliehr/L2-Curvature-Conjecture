import Curvature.Bel.Conventions
import Curvature.Einstein.Cap.Local.Orientation
import Curvature.Geometry.ObserverTensor
import Curvature.Geometry.Temporal.Orientation.Regularity
import Curvature.Measure.Coarea.NullSetting.Smooth

/-!
# The ambient slab of a short null hypersurface

Definition `st:short-null:setting`, the spacetime and its leaves. The leaves of the clock are
spacelike exactly when its gradient is timelike. The lapse and the future unit normal are
those of the clock, with `T♭ = -n dt` and `dt(T) = n⁻¹`. The clock fixes the time orientation.
The manifold can have time faces, with smoothness by local extension, and the clock may take
values beyond the interval of a null slab. The bound `n ≤ 1` is imposed with the null slab, on
its own time interval.
-/

open Filter Set Manifold Module Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A field with smooth local representatives is a smooth section of the tangent bundle. -/
theorem contMDiff_field {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {Y : ∀ p : M, TangentSpace I p} (hY : SmoothField I Y) :
    ContMDiff I I.tangent ∞ (fun z => TotalSpace.mk' E z (Y z)) := fun z => by
  letI := FiniteDimensional.complete ℝ E
  have hz := mem_extChartAt_source (I := I) z
  obtain ⟨F,U,hF⟩ := hY z z hz
  have hc : ContMDiffAt I 𝓘(ℝ,E) ∞ (extChartAt I z) z := contMDiffAt_extChartAt
  have hv : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞
      (fun y => (⟨y,F y⟩ : TangentBundle 𝓘(ℝ,E) E)) (extChartAt I z z) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr (hF.smooth.contDiffAt (hF.isOpen.mem_nhds hF.mem))
  refine (hv.mpullback_vectorField_preimage hc (chartD_invertible I hz)
    (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) z,
    hc.continuousAt.preimage_mem_nhds (hF.isOpen.mem_nhds hF.mem)] with q hq hU
  have h : (chartD I z q).inverse (F (extChartAt I z q)) = Y q := by
    rw [hF.eval hq hU]
    exact (chartD_invertible I hq).inverse_apply_self _
  exact congrArg (TotalSpace.mk' E q) h.symm

/-- A smooth Lorentzian four-manifold with a smooth clock whose leaves are spacelike. -/
structure Ambient (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (g : BilinearField I M)
    (t : M → ℝ) : Prop where
  dim : finrank ℝ E = 4
  atlas : HasChartExtensions I I (id : M → M)
  metric : IsLorentzian I g
  clock : SmoothScalar I t
  timelike : ∀ p, clockSquare I g t p < 0

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {p : M}

/-- The clock gradient is timelike at p exactly when the differential of the clock does not
vanish and the metric is positive definite on its kernel, the tangent space of the leaf. -/
theorem spacelike_iff (hg : IsLorentzian I g) : clockSquare I g t p < 0 ↔
    mvfderiv I t p ≠ 0 ∧ ∀ v : TangentSpace I p, mvfderiv I t p v = 0 → v ≠ 0 → 0 < g p v v := by
  have hG (v : TangentSpace I p) : g p (gradient I g t p) v = mvfderiv I t p v :=
    hg.toSmoothMetric.gradient_pairing t p v
  obtain ⟨b,hb⟩ := hg.frame p
  constructor
  · intro h
    refine ⟨fun h0 => ?_,fun v hv hn => hg.toSmoothMetric.level_pos hb h hv hn⟩
    rw [clockSquare,hG,h0] at h
    exact lt_irrefl _ h
  · rintro ⟨h0,h⟩
    by_contra! hc
    have hd : clockSquare I g t p = mvfderiv I t p (gradient I g t p) := hG _
    have he := hb ⟨0,by have := hg.dim; omega⟩ ⟨0,by have := hg.dim; omega⟩
    rw [if_pos rfl,if_pos rfl] at he
    set e := b ⟨0,by have := hg.dim; omega⟩
    have he' : g p e e = -1 := he
    rcases hc.eq_or_lt with hz | hp
    · by_cases hG0 : gradient I g t p = 0
      · refine h0 (ContinuousLinearMap.ext fun v => ?_)
        rw [← hG,hG0,map_zero]
      · have := h _ (hd.symm.trans hz.symm) hG0
        exact this.ne hz
    · let a := mvfderiv I t p e / clockSquare I g t p
      let w := e - a • gradient I g t p
      have hw : mvfderiv I t p w = 0 := by
        rw [map_sub,map_smul,← hd,smul_eq_mul,div_mul_cancel₀ _ hp.ne',sub_self]
      have hw' : 0 ≤ g p w w := by
        by_cases hn : w = 0
        · rw [hn,map_zero]
        · exact (h w hw hn).le
      have hs : e = a • gradient I g t p + w := (add_sub_cancel _ _).symm
      have hg' : g p e e = a^2 * clockSquare I g t p + g p w w := by
        have h1 : g p w (gradient I g t p) = 0 := by rw [hg.symm,hG,hw]
        have h2 : g p (gradient I g t p) w = 0 := by rw [hG,hw]
        rw [hs]
        simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h1,h2,clockSquare]
        ring
      have := mul_nonneg (sq_nonneg a) hp.le
      linarith

namespace Ambient

variable (A : Ambient I g t) (p) (v : TangentSpace I p)
include A

theorem lapse_pos : 0 < lapse I g t p := Curvature.lapse_pos (A.timelike p)

theorem unit : g p (normal I g t p) (normal I g t p) = -1 := normal_unit (A.timelike p)

/-- `T♭ = -n dt`. -/
theorem flat : g p (normal I g t p) v = -(lapse I g t p * mvfderiv I t p v) := by
  rw [normal,map_smul,smul_apply,smul_eq_mul,A.metric.toSmoothMetric.gradient_pairing,neg_mul]

theorem spatial_iff : g p (normal I g t p) v = 0 ↔ mvfderiv I t p v = 0 := by
  rw [A.flat]
  simp [(A.lapse_pos p).ne']

/-- `dt(T) = n⁻¹`. -/
theorem clock_normal : mvfderiv I t p (normal I g t p) = (lapse I g t p)⁻¹ := by
  have h := A.flat p (normal I g t p)
  rw [A.unit,neg_inj] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The metric induced on the leaves is positive definite. -/
theorem leaf_positive {v : TangentSpace I p} (hv : mvfderiv I t p v = 0) (hn : v ≠ 0) :
    0 < g p v v := ((spacelike_iff A.metric).mp (A.timelike p)).2 v hv hn

theorem smooth_lapse : SmoothScalar I (lapse I g t) :=
  Coarea.smooth_inv_sqrt (Coarea.smooth_neg_scalar (Coarea.smooth_metric_scalar
    A.metric.toSmoothMetric (Coarea.smooth_gradient A.metric.toSmoothMetric A.clock)
    (Coarea.smooth_gradient A.metric.toSmoothMetric A.clock)))
    (fun p => neg_pos.mpr (A.timelike p))

theorem smooth_normal : SmoothField I (normal I g t) :=
  A.metric.toSmoothMetric.smooth_normal A.clock A.timelike

/-- The time orientation for which the unit normal T is future directed. -/
def orientation : DivCurl.TimeOrientation I g where
  future p v := Timelike g v ∧ g p v (normal I g t p) < 0
  local_reference p := ⟨univ,normal I g t,isOpen_univ,mem_univ p,
    (contMDiff_field A.smooth_normal).contMDiffOn,fun z _ =>
      ⟨by rw [Timelike,A.unit]; exact neg_one_lt_zero,fun _ => Iff.rfl⟩⟩

theorem normal_future : Bel.FutureUnit A.orientation (normal I g t p) :=
  ⟨⟨by rw [Timelike,A.unit]; exact neg_one_lt_zero,by rw [A.unit]; exact neg_one_lt_zero⟩,A.unit p⟩

/-- Future timelike vectors are those on which the clock increases. -/
theorem future_iff : A.orientation.future p v ↔ Timelike g v ∧ 0 < mvfderiv I t p v := by
  refine and_congr_right fun _ => ?_
  rw [A.metric.symm,A.flat,neg_lt_zero,mul_pos_iff_of_pos_left (A.lapse_pos p)]

/-- This is the only time orientation with a future normal T. -/
theorem orientation_unique {o : DivCurl.TimeOrientation I g} (ho : o.future p (normal I g t p)) :
    o.future p v ↔ A.orientation.future p v :=
  DivCurl.TimeOrientation.future_iff_reference A.metric ho v

/-- A null vector L with `g(L,T) = -1` is future directed. If `g(L,U) ≥ 0` for a future unit
vector U, then `aL - U` with `a = -g(U,T)` is spatial and has negative square. -/
theorem null_future {L : TangentSpace I p} (hL : g p L L = 0)
    (hT : g p L (normal I g t p) = -1) : Bel.FutureCausal A.orientation L := by
  refine ⟨⟨fun h => ?_,hL.le⟩,fun U hU => ?_⟩
  · rw [h,map_zero] at hT
    exact absurd hT (by simp)
  by_contra! hc
  let a := -g p U (normal I g t p)
  let Q := a • L - U
  have ha : 0 < a := neg_pos.mpr hU.1.2
  have hq : g p Q (normal I g t p) = 0 := by
    simp only [Q,a,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hT]
    ring
  have hd : mvfderiv I t p Q = 0 := (A.spatial_iff p Q).mp ((A.metric.symm _ _ _).trans hq)
  have hs : g p Q Q = -(2 * a * g p L U) - 1 := by
    simp only [Q,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hL,hU.2,A.metric.symm p U L]
    ring
  have hn : 0 ≤ g p Q Q := by
    by_cases h : Q = 0
    · rw [h,map_zero]
    · exact (A.leaf_positive p hd h).le
  have := mul_nonneg (mul_nonneg zero_le_two ha.le) hc
  linarith

section Positive

/-- The positive form `g + 2T♭⊗T♭` has squared length `a² + |Y|²` on `aT + Y`. -/
theorem positive_length (a : ℝ) {Y : TangentSpace I p} (hY : mvfderiv I t p Y = 0) :
    Observer.form (g p).toBilinForm (normal I g t p) (a • normal I g t p + Y)
      (a • normal I g t p + Y) = a^2 + g p Y Y := by
  have h₁ : g p (normal I g t p) Y = 0 := (A.spatial_iff p Y).mpr hY
  have h₂ : g p Y (normal I g t p) = 0 := (A.metric.symm _ _ _).trans h₁
  rw [Observer.form_apply]
  repeat rw [ContinuousLinearMap.toBilinForm_apply]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h₁,h₂,A.unit]
  ring

/-- The form is positive on the whole tangent space, so also on the tangent spaces of a null
hypersurface, where the metric itself is degenerate. -/
theorem positive_definite {v : TangentSpace I p} (hv : v ≠ 0) :
    0 < Observer.form (g p).toBilinForm (normal I g t p) v v :=
  A.metric.observer_positive (A.unit p) hv

end Positive
end Ambient
end Curvature.Optical.ShortNull
