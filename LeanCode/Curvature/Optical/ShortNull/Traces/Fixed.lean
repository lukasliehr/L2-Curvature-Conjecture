import Curvature.Optical.Section.Critical.Length
import Curvature.Optical.Section.Critical.MixedTensor
import Curvature.Optical.ShortNull.Sobolev.SectionFour
import Curvature.Optical.ShortNull.Sobolev.SlabSix
import Curvature.Optical.ShortNull.Traces.Integrate
import Curvature.Optical.ShortNull.Traces.SliceTensor
import Curvature.Optical.SignedPhase.Leaf

/-!
# Slice traces and short-face Sobolev bounds of a fixed signed phase

Theorem `st:short-null:fixed:traces`. All slices have leaf charts and all short faces have
transported charts of the constant `9 K⁶`. The scalar, tensor and array traces on the sections
integrate over the face, and the scalar short-slab theorem is used with the lapse bound `1/2`.
All norms are extended. A field on the face only has to be smooth on each slice.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.FixedPhase
open Angular (Sphere planeAt)
open CoordinateDensity (differentialLength)
open Section.Critical (GradientConstant HalfConstant Magnitude arrayRate)
open ShortNull (slabConstant LeafTensor sliceTensor leafLength)

/-- The displayed choice of `C(K)`, with the planar constants `S₁ = S_{3/2}`, `S₂ = S_{1/2}`. -/
def traceConstant (S₁ S₂ K : ℝ) : ℝ :=
  max (max ((9*K^6) ^ (9/4:ℝ)) (√(2*S₁) * (9*K^6) ^ 2))
    (max (max 1 S₂ * (9*K^6) ^ (7/2:ℝ))
      (max (4 * (9*K^6) ^ 3) (√2 * slabConstant (9*K^6))))

section Constant
variable (S₁ S₂ K : ℝ)

theorem half_le_trace : (9*K^6) ^ (9/4:ℝ) ≤ traceConstant S₁ S₂ K :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem critical_le_trace : √(2*S₁) * (9*K^6) ^ 2 ≤ traceConstant S₁ S₂ K :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem range_le_trace : max 1 S₂ * (9*K^6) ^ (7/2:ℝ) ≤ traceConstant S₁ S₂ K :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem four_le_trace : 4 * (9*K^6) ^ 3 ≤ traceConstant S₁ S₂ K :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem slab_le_trace : √2 * slabConstant (9*K^6) ≤ traceConstant S₁ S₂ K :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

variable {K}

theorem trace_pos (hK : 1 ≤ K) : 0 < traceConstant S₁ S₂ K :=
  (Real.rpow_pos_of_pos (by positivity) _).trans_le (half_le_trace S₁ S₂ K)

end Constant

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P r)]
    [∀ r, IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {F : ℝ × N → M} {σ : ℝ}
    {u : M × Sphere → ℝ} {t₀ t₁ K : ℝ}
    (h : FixedPhase (V := EuclideanSpace ℝ (Fin 3)) I g J t P j o F σ u t₀ t₁ K)
    (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) {S₁ S₂ : ℝ}
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))

section Slice
variable [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin 3))) (r : J) (v : ℝ)

/-- The volume of the induced metric on a slice. -/
def sliceVolume : Measure (P r) := (h.slab.slice_metric r).volumeMeasure b

/-- Theorem `st:short-null:fixed:traces`(1), the half trace of a scalar. -/
theorem half_trace {f : P r → ℝ} (hf : ContMDiff S 𝓘(ℝ,ℝ) ∞ f) :
    ((h.leafChart r θ e).chart v).half f ≤ ENNReal.ofReal (traceConstant S₁ S₂ K) *
      (eLpNorm f 2 (h.sliceVolume b r) +
        eLpNorm (differentialLength (inducedField S I (j r) g) f) 2 (h.sliceVolume b r)) := by
  refine ((h.leafChart r θ e).trace_bounds b (hf.of_le (by simp)) v).1.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  refine le_trans ?_ (half_le_trace S₁ S₂ K)
  exact mul_le_of_le_one_left (Real.rpow_nonneg (zero_le_one.trans h.one_le_const) _)
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num))

/-- The two section traces for any length with a compatible derivative. -/
theorem magnitude_trace (h₁ : GradientConstant S₁) (h₂ : HalfConstant S₂) {a d : P r → ℝ}
    (m : Magnitude (inducedField S I (j r) g) a d) :
    eLpNorm a 2 ((h.leafChart r θ e).chart v).area ≤ ENNReal.ofReal (traceConstant S₁ S₂ K) *
        (eLpNorm a 2 (h.sliceVolume b r) + eLpNorm d (3/2) (h.sliceVolume b r)) ∧
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≤ 4 →
        eLpNorm a p ((h.leafChart r θ e).chart v).area ≤
          ENNReal.ofReal (traceConstant S₁ S₂ K) *
            (eLpNorm a 2 (h.sliceVolume b r) + eLpNorm d 2 (h.sliceVolume b r)) := by
  constructor
  · by_cases hf : eLpNorm a 2 (h.sliceVolume b r) < ⊤
    · refine (Section.Critical.magnitude_critical (h.leafChart r θ e) b m h₁ hf v).trans ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (critical_le_trace S₁ S₂ K)) le_add_self
    · rw [not_lt_top_iff.mp hf,top_add,ENNReal.mul_top]
      · exact le_top
      · exact (ENNReal.ofReal_pos.mpr (trace_pos S₁ S₂ h.one_le)).ne'
  · intro p hp hp'
    refine (Section.Critical.magnitude_range (h.leafChart r θ e) b m h₂ v hp hp').trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (range_le_trace S₁ S₂ K)) _

/-- Theorem `st:short-null:fixed:traces`(2) on a slice, for arrays. -/
theorem array_trace (h₁ : GradientConstant S₁) (h₂ : HalfConstant S₂) {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {U : P r → G}
    (hU : ContMDiff S 𝓘(ℝ,G) ∞ U) :
    eLpNorm U 2 ((h.leafChart r θ e).chart v).area ≤ ENNReal.ofReal (traceConstant S₁ S₂ K) *
        (eLpNorm U 2 (h.sliceVolume b r) +
          eLpNorm (arrayRate (h.slab.slice_metric r) U) (3/2) (h.sliceVolume b r)) ∧
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≤ 4 →
        eLpNorm U p ((h.leafChart r θ e).chart v).area ≤
          ENNReal.ofReal (traceConstant S₁ S₂ K) * (eLpNorm U 2 (h.sliceVolume b r) +
            eLpNorm (arrayRate (h.slab.slice_metric r) U) 2 (h.sliceVolume b r)) := by
  have hm := h.magnitude_trace θ e b r v h₁ h₂
    (Section.Critical.array_magnitude (h.slab.slice_metric r) hU)
  simp only [eLpNorm_norm] at hm
  exact hm

/-- Theorem `st:short-null:fixed:traces`(2) on a slice, for tensors. -/
theorem tensor_trace (h₁ : GradientConstant S₁) (h₂ : HalfConstant S₂) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {B : Basis κ ℝ (EuclideanSpace ℝ (Fin 3))} {k l : ℕ}
    {U : Tensor.Field (EuclideanSpace ℝ (Fin 3)) (P r) k l} (hU : Tensor.RegularOn B ∞ U univ) :
    eLpNorm (fun z => (h.slab.slice_metric r).tensorNorm (U z)) 2
        ((h.leafChart r θ e).chart v).area ≤ ENNReal.ofReal (traceConstant S₁ S₂ K) *
        (eLpNorm (fun z => (h.slab.slice_metric r).tensorNorm (U z)) 2 (h.sliceVolume b r) +
          eLpNorm (fun z => (h.slab.slice_metric r).tensorNorm (Tensor.covariantDerivative B
            (h.slab.slice_metric r).toSmoothMetric U z)) (3/2) (h.sliceVolume b r)) ∧
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≤ 4 →
        eLpNorm (fun z => (h.slab.slice_metric r).tensorNorm (U z)) p
          ((h.leafChart r θ e).chart v).area ≤ ENNReal.ofReal (traceConstant S₁ S₂ K) *
          (eLpNorm (fun z => (h.slab.slice_metric r).tensorNorm (U z)) 2 (h.sliceVolume b r) +
            eLpNorm (fun z => (h.slab.slice_metric r).tensorNorm (Tensor.covariantDerivative B
              (h.slab.slice_metric r).toSmoothMetric U z)) 2 (h.sliceVolume b r)) :=
  h.magnitude_trace θ e b r v h₁ h₂
    (Section.Critical.tensor_magnitude (h.slab.slice_metric r) hU)

/-- Theorem `st:short-null:fixed:traces`(3) on a slice, the homogeneous trace. -/
theorem four_trace {f : P r → ℝ} (hf : ContMDiff S 𝓘(ℝ,ℝ) ∞ f)
    (h₆ : eLpNorm f 6 (h.sliceVolume b r) < ⊤) :
    eLpNorm f 4 ((h.leafChart r θ e).chart v).area ^ 4 ≤
      ENNReal.ofReal (traceConstant S₁ S₂ K) * eLpNorm f 6 (h.sliceVolume b r) ^ 3 *
        eLpNorm (differentialLength (inducedField S I (j r) g) f) 2 (h.sliceVolume b r) := by
  refine ((h.leafChart r θ e).four_le b (hf.of_le (by simp)) h₆ v).trans ?_
  exact mul_le_mul_left (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (four_le_trace S₁ S₂ K)) _) _

end Slice

section Face
variable [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ N] {r s : ℝ} (hs : Icc r s ⊆ J.carrier)
    (v : ℝ) (hrs : r < s) {τ : ℝ}

omit [∀ r, IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ (P r)] in
/-- The sections of a short face are the level sets in the slices. -/
theorem cross_eq (hτ : τ ∈ Icc r s) : (h.nullSlab θ e hs v hrs).cross τ =
    j ⟨τ,hs hτ⟩ '' ((fun z => u (j ⟨τ,hs hτ⟩ z,θ)) ⁻¹' {v}) := by
  ext p
  constructor
  · rintro ⟨⟨_,hu⟩,ht⟩
    obtain ⟨z,rfl⟩ : p ∈ range (j ⟨τ,hs hτ⟩) := by
      rw [h.slab.levels]
      exact ht
    exact ⟨z,hu,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    have ht : t (j ⟨τ,hs hτ⟩ z) = τ := h.slab.level _ z
    exact ⟨⟨by rw [ht]; exact hτ,hz⟩,ht⟩

variable [MeasurableSpace M] [BorelSpace M] [∀ r, MeasurableSpace (P r)]
    [∀ r, BorelSpace (P r)]

private theorem area_congr {Q Q' : Set M} (hQ : Q = Q') {C C' : ℝ}
    (A : ShortNull.SurfaceChart I g Q C) (B : ShortNull.SurfaceChart I g Q' C') :
    A.area = B.area := by
  subst hQ
  exact A.area_eq B

/-- The section area of a short face is the area in the slice. -/
theorem section_area (hτ : τ ∈ Icc r s) : (h.nullSlab θ e hs v hrs).areaAt τ =
    ((h.leafChart ⟨τ,hs hτ⟩ θ e).chart v).area.map (j ⟨τ,hs hτ⟩) := by
  rw [ShortNull.Slab.areaAt_eq _ hτ,← ShortNull.SurfaceChart.push_area _
    h.slab.metric.toSmoothMetric (h.slab.smooth _) (h.slab.embedding _)]
  exact area_congr (h.cross_eq θ e hs v hrs hτ) _ _

theorem section_norm {G : Type*} [NormedAddCommGroup G] (W : M → G) (p : ℝ≥0∞)
    (hτ : τ ∈ Icc r s) : eLpNorm W p ((h.nullSlab θ e hs v hrs).areaAt τ) =
      eLpNorm (W ∘ j ⟨τ,hs hτ⟩) p ((h.leafChart ⟨τ,hs hτ⟩ θ e).chart v).area := by
  have hm : MeasurableSet (range (j ⟨τ,hs hτ⟩)) := by
    rw [h.slab.levels]
    exact h.slab.clock.continuous.measurable (measurableSet_singleton _)
  rw [h.section_area θ e hs v hrs hτ]
  exact ((h.slab.embedding _).measurableEmbedding hm).eLpNorm_map_measure

variable [SecondCountableTopology M] [∀ r, SecondCountableTopology (P r)] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The two face traces for any length with compatible derivatives on the slices. -/
theorem magnitude_face (h₁ : GradientConstant S₁) (h₂ : HalfConstant S₂) {W : M → ℝ}
    {d : ∀ r : J, P r → ℝ}
    (m : ∀ q : J, q.val ∈ Icc r s → Magnitude (inducedField S I (j q) g) (W ∘ j q) (d q)) :
    eLpNorm W 2 (h.nullSlab θ e hs v hrs).nullMeasure ≤
        ENNReal.ofReal (traceConstant S₁ S₂ K) * ⨆ q : Icc r s,
          (eLpNorm (W ∘ j ⟨q,hs q.2⟩) 2 (h.sliceVolume b ⟨q,hs q.2⟩) +
            eLpNorm (d ⟨q,hs q.2⟩) (3/2) (h.sliceVolume b ⟨q,hs q.2⟩)) ∧
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≤ 4 → eLpNorm W p (h.nullSlab θ e hs v hrs).nullMeasure ≤
        ENNReal.ofReal (traceConstant S₁ S₂ K) * ⨆ q : Icc r s,
          (eLpNorm (W ∘ j ⟨q,hs q.2⟩) 2 (h.sliceVolume b ⟨q,hs q.2⟩) +
            eLpNorm (d ⟨q,hs q.2⟩) 2 (h.sliceVolume b ⟨q,hs q.2⟩)) := by
  constructor
  · refine ShortNull.Slab.face_uniform _ two_ne_zero (by simp) fun q hq => ?_
    rw [h.section_norm θ e hs v hrs W 2 hq]
    refine (h.magnitude_trace θ e b ⟨q,hs hq⟩ v h₁ h₂ (m _ hq)).1.trans ?_
    exact mul_le_mul_right (le_iSup (fun q : Icc r s =>
      eLpNorm (W ∘ j ⟨q,hs q.2⟩) 2 (h.sliceVolume b ⟨q,hs q.2⟩) +
        eLpNorm (d ⟨q,hs q.2⟩) (3/2) (h.sliceVolume b ⟨q,hs q.2⟩)) ⟨q,hq⟩) _
  · intro p hp hp'
    refine ShortNull.Slab.face_uniform _ (two_pos.trans_le hp).ne'
      (hp'.trans_lt (by simp)).ne fun q hq => ?_
    rw [h.section_norm θ e hs v hrs W p hq]
    refine ((h.magnitude_trace θ e b ⟨q,hs hq⟩ v h₁ h₂ (m _ hq)).2 p hp hp').trans ?_
    exact mul_le_mul_right (le_iSup (fun q : Icc r s =>
      eLpNorm (W ∘ j ⟨q,hs q.2⟩) 2 (h.sliceVolume b ⟨q,hs q.2⟩) +
        eLpNorm (d ⟨q,hs q.2⟩) 2 (h.sliceVolume b ⟨q,hs q.2⟩)) ⟨q,hq⟩) _

/-- Theorem `st:short-null:fixed:traces`(2) on a face, for arrays. -/
theorem array_face (h₁ : GradientConstant S₁) (h₂ : HalfConstant S₂) {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {U : M → G}
    (hU : ∀ q : J, q.val ∈ Icc r s → ContMDiff S 𝓘(ℝ,G) ∞ (U ∘ j q)) :
    eLpNorm U 2 (h.nullSlab θ e hs v hrs).nullMeasure ≤
        ENNReal.ofReal (traceConstant S₁ S₂ K) * ⨆ q : Icc r s,
          (eLpNorm (U ∘ j ⟨q,hs q.2⟩) 2 (h.sliceVolume b ⟨q,hs q.2⟩) +
            eLpNorm (arrayRate (h.slab.slice_metric ⟨q,hs q.2⟩) (U ∘ j ⟨q,hs q.2⟩)) (3/2)
              (h.sliceVolume b ⟨q,hs q.2⟩)) ∧
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≤ 4 → eLpNorm U p (h.nullSlab θ e hs v hrs).nullMeasure ≤
        ENNReal.ofReal (traceConstant S₁ S₂ K) * ⨆ q : Icc r s,
          (eLpNorm (U ∘ j ⟨q,hs q.2⟩) 2 (h.sliceVolume b ⟨q,hs q.2⟩) +
            eLpNorm (arrayRate (h.slab.slice_metric ⟨q,hs q.2⟩) (U ∘ j ⟨q,hs q.2⟩)) 2
              (h.sliceVolume b ⟨q,hs q.2⟩)) := by
  have hm := h.magnitude_face θ e hs v hrs b h₁ h₂ (W := fun p => ‖U p‖)
    (d := fun q => arrayRate (h.slab.slice_metric q) (U ∘ j q))
    fun q hq => Section.Critical.array_magnitude (h.slab.slice_metric q) (hU q hq)
  have he (q : J) (p : ℝ≥0∞) (μ : Measure (P q)) :
      eLpNorm ((fun p => ‖U p‖) ∘ j q) p μ = eLpNorm (U ∘ j q) p μ := eLpNorm_norm (U ∘ j q)
  simp only [eLpNorm_norm,he] at hm
  exact hm

/-- Theorem `st:short-null:fixed:traces`(2) on a face, for tensors on the kernel of `dt`. -/
theorem tensor_face (h₁ : GradientConstant S₁) (h₂ : HalfConstant S₂) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {B : Basis κ ℝ (EuclideanSpace ℝ (Fin 3))} {k l : ℕ}
    {U : LeafTensor h.slab k l}
    (hU : ∀ q : J, q.val ∈ Icc r s → Tensor.RegularOn B ∞ (sliceTensor h.slab U q) univ) :
    eLpNorm (leafLength h.slab U) 2 (h.nullSlab θ e hs v hrs).nullMeasure ≤
        ENNReal.ofReal (traceConstant S₁ S₂ K) * ⨆ q : Icc r s,
          (eLpNorm (leafLength h.slab U ∘ j ⟨q,hs q.2⟩) 2 (h.sliceVolume b ⟨q,hs q.2⟩) +
            eLpNorm (fun z => (h.slab.slice_metric ⟨q,hs q.2⟩).tensorNorm
              (Tensor.covariantDerivative B (h.slab.slice_metric ⟨q,hs q.2⟩).toSmoothMetric
                (sliceTensor h.slab U ⟨q,hs q.2⟩) z)) (3/2) (h.sliceVolume b ⟨q,hs q.2⟩)) ∧
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≤ 4 →
        eLpNorm (leafLength h.slab U) p (h.nullSlab θ e hs v hrs).nullMeasure ≤
        ENNReal.ofReal (traceConstant S₁ S₂ K) * ⨆ q : Icc r s,
          (eLpNorm (leafLength h.slab U ∘ j ⟨q,hs q.2⟩) 2 (h.sliceVolume b ⟨q,hs q.2⟩) +
            eLpNorm (fun z => (h.slab.slice_metric ⟨q,hs q.2⟩).tensorNorm
              (Tensor.covariantDerivative B (h.slab.slice_metric ⟨q,hs q.2⟩).toSmoothMetric
                (sliceTensor h.slab U ⟨q,hs q.2⟩) z)) 2 (h.sliceVolume b ⟨q,hs q.2⟩)) := by
  refine h.magnitude_face θ e hs v hrs b h₁ h₂
    (d := fun q z => (h.slab.slice_metric q).tensorNorm (Tensor.covariantDerivative B
      (h.slab.slice_metric q).toSmoothMetric (sliceTensor h.slab U q) z)) fun q hq => ?_
  rw [show leafLength h.slab U ∘ j q = fun z => (h.slab.slice_metric q).tensorNorm
    (sliceTensor h.slab U q z) from funext fun z => ShortNull.leafLength_slice h.slab U q z]
  exact Section.Critical.tensor_magnitude (h.slab.slice_metric q) (hU q hq)

omit [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
  [∀ r, SecondCountableTopology (P r)] [∀ r, IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ (P r)] in
/-- Theorem `st:short-null:fixed:traces`(3) on a face, the short slab Sobolev bound. -/
theorem face_six {f : M → ℝ} (hf : (h.nullSlab θ e hs v hrs).Regular f) :
    let T := h.nullSlab θ e hs v hrs
    eLpNorm f 6 T.nullMeasure ≤ ENNReal.ofReal (traceConstant S₁ S₂ K) *
      (eLpNorm (T.sectionRate f) 2 T.nullMeasure + eLpNorm (T.nullRate f) 2 T.nullMeasure +
        eLpNorm f 2 T.nullMeasure + T.initial.half f) := by
  intro T
  by_cases h₂ : eLpNorm f 2 T.nullMeasure < ⊤
  · refine (T.sobolev_weighted hf (m := 1/2) (by norm_num)
      (fun p _ => (h.lapse_mem p).1) h₂).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine le_of_eq_of_le ?_ (slab_le_trace S₁ S₂ K)
    rw [Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow,← Real.sqrt_inv]
    norm_num
  · rw [not_lt_top_iff.mp h₂]
    simp [ENNReal.mul_top,(trace_pos S₁ S₂ h.one_le)]

end Face
end Curvature.Optical.FixedPhase
