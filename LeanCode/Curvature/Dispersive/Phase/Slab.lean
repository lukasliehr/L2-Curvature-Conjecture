import Curvature.Geometry.MaximalSlab.Geometry
import Curvature.Geometry.Temporal.Orientation
import Curvature.Measure.Coarea.NullSetting.Basic

/-!
# Time slabs

Definition `st:dispersive:setting` (S1) and Lemma `st:fm150-1:maximal-slab`.
A time slab is a temporal slab with a smooth clock onto its interval,
past-directed clock gradient and chart transitions with local open extensions,
the boundary convention of `st:coarea:conventions` (C1). The slices, their metrics and
measures are those of `Coarea.TemporalSlab`. A slice gradient is represented by the ambient vector
`Coarea.sliceGradient`, and `slice_gradient` identifies it with the gradient of
the restriction for the induced metric. A maximal slab is a time slab with its
full leaves, metrics and volumes unchanged.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal Manifold Topology ContDiff
noncomputable section

namespace Curvature.Dispersive

open Coarea (sliceGradient)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M]

local notation "S" => 𝓘(ℝ,V)

/-- A time slab over J, (S1). Its manifold is nonempty since the clock is onto J. -/
structure TimeSlab (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (g : BilinearField I M) (J : Time.Domain) (t : M → ℝ)
    (P : J → Type*) [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    (j : ∀ r, P r → M) (o : DivCurl.TimeOrientation I g) : Prop
    extends Coarea.TemporalSlab (V := V) I g J t P j where
  atlas : HasChartExtensions I I (id : M → M)
  smooth_clock : SmoothScalar I t
  onto : range t = J.carrier
  past : ∀ p, o.future p (-gradient I g t p)

variable {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t f : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M}

section Temporal

variable (h : Coarea.TemporalSlab (V := V) I g J t P j)
include h

theorem time_pair (p : M) (x : TangentSpace I p) :
    g p (normal I g t p) x = -lapse I g t p * mvfderiv I t p x := by
  rw [normal,map_smul,smul_apply,smul_eq_mul,h.metric.toSmoothMetric.gradient_pairing]

theorem time_perp_iff (p : M) (x : TangentSpace I p) :
    g p (normal I g t p) x = 0 ↔ mvfderiv I t p x = 0 := by
  rw [time_pair h]
  simp [(h.lapse_pos p).ne']

/-- dt(T) = 1/n. -/
theorem time_normal (p : M) : mvfderiv I t p (normal I g t p) = (lapse I g t p)⁻¹ := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr (h.lapse_pos p).ne')
  rw [← time_pair h,h.unit,neg_mul,mul_inv_cancel₀ (h.lapse_pos p).ne']

theorem sliceGradient_perp (f : M → ℝ) (p : M) :
    g p (normal I g t p) (sliceGradient I g t f p) = 0 := by
  rw [sliceGradient,map_add,map_smul,h.unit,smul_eq_mul,h.metric.symm,
    h.metric.toSmoothMetric.gradient_pairing,mul_neg_one]
  exact add_neg_cancel _

theorem sliceGradient_tangent (f : M → ℝ) (p : M) :
    mvfderiv I t p (sliceGradient I g t f p) = 0 :=
  (time_perp_iff h p _).mp (sliceGradient_perp h f p)

theorem sliceGradient_pair (f : M → ℝ) {p : M} {v : TangentSpace I p}
    (hv : mvfderiv I t p v = 0) : g p (sliceGradient I g t f p) v = mvfderiv I f p v := by
  rw [sliceGradient,map_add,add_apply,map_smul,smul_apply,(time_perp_iff h p v).mpr hv,
    smul_zero,add_zero,h.metric.toSmoothMetric.gradient_pairing]

omit h [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The splitting Df = −(Tf)T + ∇f. -/
theorem gradient_split (f : M → ℝ) (p : M) : gradient I g f p =
    -(mvfderiv I f p (normal I g t p)) • normal I g t p + sliceGradient I g t f p := by
  rw [sliceGradient,neg_smul]
  abel

omit [IsManifold I ∞ M] in
theorem restrict_deriv {r : J} {x : P r} (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f (j r x))
    (v : TangentSpace S x) :
    mvfderiv S (f ∘ j r) x v = mvfderiv I f (j r x) (mfderiv S I (j r) x v) :=
  DFunLike.congr_fun (mfderiv_comp x hf ((h.smooth r).mdifferentiable (by simp) x)) v

variable [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

/-- The ambient representative is the gradient of the restriction to the slice. -/
theorem slice_gradient {r : J} {x : P r} (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f (j r x)) :
    mfderiv S I (j r) x (gradient S (inducedField S I (j r) g) (f ∘ j r) x) =
      sliceGradient I g t f (j r x) := by
  have ht : sliceGradient I g t f (j r x) ∈ LinearMap.ker (mvfderiv I t (j r x)).toLinearMap :=
    sliceGradient_tangent h f _
  rw [← h.tangent_eq_ker r x] at ht
  obtain ⟨w,hw⟩ := ht
  have hW : w = gradient S (inducedField S I (j r) g) (f ∘ j r) x := by
    apply (h.slice_metric r).toSmoothMetric.gradient_unique
    intro v
    rw [inducedField_apply,restrict_deriv h hf]
    change g (j r x) ((mfderiv S I (j r) x).toLinearMap w) _ = _
    rw [hw,sliceGradient_pair h f (h.dt_slice r x v)]
  rw [← hW]
  exact hw

end Temporal

namespace TimeSlab

variable {o : DivCurl.TimeOrientation I g}
    (h : TimeSlab (V := V) I g J t P j o)
include h

theorem nonempty : Nonempty M := by
  obtain ⟨a,ha,_⟩ := J.proper
  rw [← h.onto] at ha
  exact ha.nonempty

/-- The boundary consists of the slices at the included endpoints. -/
theorem boundary_eq : I.boundary M = t ⁻¹' (J.carrier \ _root_.interior J.carrier) :=
  Set.ext fun p => h.boundary p

/-- The orientation is the one determined by the clock. -/
theorem future_iff (p : M) (v : TangentSpace I p) :
    o.future p v ↔ Timelike g v ∧ 0 < mvfderiv I t p v := by
  obtain ⟨U,Y,_,hp,_,H⟩ := o.local_reference p
  obtain ⟨ht,he⟩ := H p hp
  have hm := (h.clock_cone_iff_dt_pos _).mp ((he _).mp (h.past p)).2
  rw [← h.clock_cone_iff_dt_pos]
  exact (he v).trans (h.clock_cone_iff_reference ht hm v).symm

theorem normal_future (p : M) : o.future p (normal I g t p) :=
  (h.future_iff p _).mpr ⟨by rw [Timelike,h.unit]; exact neg_one_lt_zero,h.normal_dt_pos p⟩

end TimeSlab

end Curvature.Dispersive

namespace Curvature.MaximalSlab

open Harmonic (X)
open Temporal (Leaf inclusion)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField (𝓡∂ 4) M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation (𝓡∂ 4) g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)
include h

/-- Lemma `st:fm150-1:maximal-slab`. The full fibres of a maximal slab, with the
smooth structure given in its definition, form a time slab. -/
theorem timeSlab :
    Dispersive.TimeSlab (V := X) (𝓡∂ 4) g J t (Leaf J t) (inclusion J t) o :=
  ⟨h.slab,h.atlas,h.clock,h.onto,h.past⟩

/-- The temporal slice metric is the metric used on the maximal leaf. -/
theorem slice_metric_eq (s : J) :
    (h.timeSlab.slice_metric s : IsRiemannian 𝓘(ℝ,X)
      (inducedField 𝓘(ℝ,X) (𝓡∂ 4) (inclusion J t s) g)) = (h.level s).spatial := rfl

/-- The timelike condition uses the inverse Lorentzian metric. -/
theorem clock_square (p : M) : g p (gradient (𝓡∂ 4) g t p) (gradient (𝓡∂ 4) g t p) < 0 ∧
    lapse (𝓡∂ 4) g t p =
      (Real.sqrt (-g p (gradient (𝓡∂ 4) g t p) (gradient (𝓡∂ 4) g t p)))⁻¹ ∧
    normal (𝓡∂ 4) g t p = -lapse (𝓡∂ 4) g t p • gradient (𝓡∂ 4) g t p :=
  ⟨h.timelike p,rfl,rfl⟩

end Curvature.MaximalSlab
