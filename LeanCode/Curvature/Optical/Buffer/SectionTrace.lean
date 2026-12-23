import Curvature.Optical.Buffer.ConnectionBounds
import Curvature.Optical.Buffer.Face
import Curvature.Optical.ShortNull.Trace

/-!
# Section traces of the prepared connection

`st:fd115-1:frame`. The inverse of the phase chart on a slice is a leaf chart of constant `A²` for
the increasing phase. The uniform slice-to-section trace bounds each connection coefficient in `L⁴`
of a section by its slice norms, and transverse integration bounds the array in `L²`. For the buffer
constants 2 and `2√2` the constant is absolute.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open CoordinateDensity (differentialLength)
open NormalizedPhase (AngularBasis label label_norm)
open PhaseSlab (sliceVolume sectionArea)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

namespace BufferSlab.Charts

variable {S Λ A t : ℝ} {B : BufferSlab S Λ} (h : B.Charts A) (ht : t ∈ Icc 0 S) {θ : Sphere}
include h ht

/-- The inverse phase chart `(v,y) ↦ Ψ_{t,ω}⁻¹(v,y)` is a leaf chart of constant `A²` for `u_ω`. -/
theorem exists_leafChart (a : AngularBasis θ) :
    ∃ Φ : ShortNull.LeafChart 𝓘(ℝ,Space) (B.slab.h t) (fun x => B.u (t,x,θ)) (A^2),
      ∀ z, Φ.map z = B.chart a (t,z) := by
  obtain ⟨e,he,-⟩ := NormalizedPhase.cut_slice a (h.slices θ) ht
  have he' : (e : ℝ × R₂ → Space) = fun z => B.chart a (t,z) := funext he
  refine ⟨⟨B.slab.riemannian t ht,one_le_pow₀ h.one_le,e,fun z => ?_,fun z w => ?_⟩,he⟩
  · rw [he]
    exact h.u_chart a ht z
  · have h1 := h.labelForm_bounds a ht z w
    rw [label_norm] at h1
    rw [mfderiv_eq_fderiv,he']
    exact h1

/-- The `L⁴` norm on a section of a component of an array, from its slice norms. -/
theorem component_four {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (v : ℝ) :
    eLpNorm f 4 (sectionArea B.phase t v θ) ≤
      ENNReal.ofReal (A * ((4 * Sobolev.S₃^3)^(1/4:ℝ) * (A^2)^(3/2:ℝ))) *
        (eLpNorm f 2 (sliceVolume B.slab t) +
          eLpNorm (differentialLength (B.slab.h t) f) 2 (sliceVolume B.slab t)) := by
  let a := PhaseSlab.planeBasis θ
  obtain ⟨Φ,hΦ⟩ := h.exists_leafChart ht a
  have hA := zero_lt_one.trans_le h.one_le
  have h1 := (Φ.trace_bounds (stdOrthonormalBasis ℝ Space) hf.contMDiff v).2.2.2
  have h2 := ((Φ.chart v).eLpNorm_comparison f 4).2
  have h3 := CoordinateDensity.eLpNorm_le_of_measure_le (by positivity)
    (h.section_labels_le ht a v) f 4
  have hm : Measurable fun y : R₂ => B.chart a (t,(v,y)) :=
    ((h.chart_contDiff ht a).continuous.comp
      (continuous_const.prodMk continuous_id)).measurable
  rw [eLpNorm_map_measure hf.continuous.aestronglyMeasurable hm.aemeasurable] at h3
  have h4 : (Φ.chart v).map = fun y => B.chart a (t,(v,y)) := funext fun y => hΦ (v,y)
  rw [h4] at h2
  have h5 : sliceVolume B.slab t = Φ.riemannian.volumeMeasure (stdOrthonormalBasis ℝ Space) :=
    dif_pos ht
  have h6 : (A^2)^((4:ℝ≥0∞).toReal)⁻¹ * (A^2)^((4:ℝ≥0∞).toReal)⁻¹ = A := by
    rw [← Real.rpow_add (by positivity),← Real.rpow_natCast A 2,← Real.rpow_mul hA.le]
    norm_num
  rw [h5]
  refine (h3.trans (mul_le_mul_right (h2.trans (mul_le_mul_right h1 _)) _)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),h6,
    ← ENNReal.ofReal_mul hA.le]
  rfl

omit h in
/-- The differential of a component is bounded by the gradients of the array. -/
theorem component_length {ι : Type*} [Fintype ι] (f : ι → ℝ × Space → ℝ) (i : ι) (x : Space) :
    differentialLength (B.slab.h t) (fun x => f i (t,x)) x ≤ SliceFrame.dsize B.slab f (t,x) := by
  have hi := PhaseSlab.slice_invertible (D := B.slab) (p := (t,x)) ht
  have h1 : mvfderiv 𝓘(ℝ,Space) (fun x => f i (t,x)) x =
      B.slab.slice (t,x) (B.slab.grad (t,x) (f i)) :=
    ContinuousLinearMap.ext fun w => (B.slab.grad_pair (p := (t,x)) ht (f i) w).symm
  have h2 : (B.slab.h t x).inverse (B.slab.slice (t,x) (B.slab.grad (t,x) (f i))) =
      B.slab.grad (t,x) (f i) := hi.inverse_apply_self _
  rw [CoordinateDensity.differentialLength_real,h1,h2,SliceFrame.dsize]
  refine Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i =>
    B.slab.slice (t,x) (B.slab.grad (t,x) (f i)) (B.slab.grad (t,x) (f i))) (fun j _ => ?_)
    (Finset.mem_univ i))
  exact (mul_nonneg (inv_nonneg.mpr B.Λ_pos.le) (sq_nonneg _)).trans (B.lower t ht x _)

/-- The `L⁴` norm on a section of an array, from bounds for its slice norms. -/
theorem array_four {hS : 0 < S} {ι : Type*} [Fintype ι] {f : ι → ℝ × Space → ℝ}
    (hf : ∀ i, SmoothFunction (Time.Domain.closedInterval hS) Space (f i)) {N : ℝ≥0∞}
    (h2 : eLpNorm (fun x => SliceFrame.size f (t,x)) 2 (sliceVolume B.slab t) ≤ N)
    (hd : eLpNorm (fun x => SliceFrame.dsize B.slab f (t,x)) 2 (sliceVolume B.slab t) ≤ N)
    (v : ℝ) : eLpNorm (fun x => SliceFrame.size f (t,x)) 4 (sectionArea B.phase t v θ) ≤
      Fintype.card ι • (ENNReal.ofReal (A * ((4 * Sobolev.S₃^3)^(1/4:ℝ) * (A^2)^(3/2:ℝ))) *
        (N + N)) := by
  have hc (i : ι) : ContDiff ℝ ∞ fun x => f i (t,x) := component_contDiff hf ht i
  have hs (x : Space) : 0 ≤ SliceFrame.size f (t,x) := Real.sqrt_nonneg _
  have hs' (x : Space) : 0 ≤ SliceFrame.dsize B.slab f (t,x) := Real.sqrt_nonneg _
  have h3 (x : Space) : ‖SliceFrame.size f (t,x)‖ ≤ ‖(∑ i, fun x => |f i (t,x)|) x‖ := by
    rw [Real.norm_of_nonneg (hs x),Finset.sum_apply,Real.norm_of_nonneg
      (Finset.sum_nonneg fun i _ => abs_nonneg _),SliceFrame.size]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => abs_nonneg _,?_⟩
    simpa only [sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |f i (t,x)|)
        fun i _ => abs_nonneg _
  refine (eLpNorm_mono h3).trans ((eLpNorm_sum_le (fun i _ =>
    (hc i).continuous.abs.aestronglyMeasurable) (by norm_num)).trans ?_)
  rw [← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (eLpNorm_mono fun x => (abs_abs _).le).trans
    ((h.component_four ht ((hc i).of_le (by simp)) v).trans (mul_le_mul_right (add_le_add
      ((eLpNorm_mono fun x => ?_).trans h2) ((eLpNorm_mono fun x => ?_).trans hd)) _))
  · rw [Real.norm_of_nonneg (hs x)]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => f i (t,x)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  · rw [Real.norm_of_nonneg (CoordinateDensity.differentialLength_nonneg _ _ _),
      Real.norm_of_nonneg (hs' x)]
    exact component_length ht f i x

end BufferSlab.Charts

/-- **Section traces of the prepared connection.** On a face of a buffer input with chart constant
two and connection constant `2√2`, the full lowered spatial connection array is bounded by `Cη` in
`L²` and `L⁴` of every section, with one absolute constant. -/
theorem exists_connection_trace : ∃ C : ℝ, 0 < C ∧ ∀ {S Λ I₀ η R : ℝ}
    (Q : BufferInput S Λ 2 I₀ (2*√2) η R) (f : Face), ∀ t ∈ Icc 0 S,
      eLpNorm (fun x => SliceFrame.size Q.frame.spatial (t,x)) 2 (f.area Q.toBufferSlab t) +
        eLpNorm (fun x => SliceFrame.size Q.frame.spatial (t,x)) 4 (f.area Q.toBufferSlab t) ≤
      ENNReal.ofReal (C*η) := by
  obtain ⟨k,hk⟩ : ∃ k, k = 2 * ((4 * Sobolev.S₃^3)^(1/4:ℝ) * ((2:ℝ)^2)^(3/2:ℝ)) := ⟨_,rfl⟩
  have hk0 : 0 ≤ k := by
    have h1 : 0 < (4 * Sobolev.S₃^3)^(1/4:ℝ) := Fourier.GraphTrace.fourCost_pos
    rw [hk]
    positivity
  refine ⟨(16 + 96*k)*(2*√2),by positivity,fun {S Λ I₀ η R} Q f t ht => ?_⟩
  have hf : ∀ I, SmoothFunction (Time.Domain.closedInterval Q.pos) Space (Q.frame.spatial I) :=
    fun I => Q.frame.conn_smooth _ _ _
  obtain ⟨h1,h2,-⟩ := Q.slice_norms ht
  have hη := Q.eta_nonneg
  have h3 := array_section Q.charts hf ht ENNReal.ofReal_ne_top f.θ f.v h1 h2
  have h4 := Q.charts.array_four ht (θ := f.θ) hf h1 h2 f.v
  refine (add_le_add h3 h4).trans ?_
  rw [← hk,← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hk0,
    ← ENNReal.ofReal_nsmul,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Curvature.Optical.Buffer
