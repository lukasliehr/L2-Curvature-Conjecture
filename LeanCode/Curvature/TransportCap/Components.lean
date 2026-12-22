import Curvature.Optical.PhaseSlab.Norms
import Curvature.Tensor.ChangeBasis
import Curvature.TransportCap.Frame
import Curvature.TransportCap.Rotation

/-!
# Components of spatial fields in an orthonormal frame

For Definition `st:fm139-1:cap-data`. The components of a slice vector and of a complex tensor in
an orthonormal frame of the slice have the metric length as their square sum. They are Borel if
the components in every chart are Borel, since the transition matrices between a chart and the
frame are Borel. Two frames are related by isometries of the arrays.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TransportCap

open Angular (Space)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.ClosedData (coords)
open Observer (OrthoFrame)
open Atlas (differential differential_apply coordinateBasis)
open Tensor (ComplexTensor complexComponents complexMetricNorm transition transition_apply)

variable {J : Time.Domain} {E M Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {D : NormalSlab J E M} {r s : ℕ} {p : ℝ × M}

variable (D) in
/-- Lowering with the slice metric. -/
def lower (hp : p.1 ∈ J.carrier) : E ≃ₗ[ℝ] Dual ℝ E :=
  (D.slice p).toBilinForm.toDual
    ⟨fun X hX => by_contra fun h => (slice_pos D hp h).ne' (hX X),
      fun X hX => by_contra fun h => (slice_pos D hp h).ne' (hX X)⟩

theorem lower_apply (hp : p.1 ∈ J.carrier) (X Y : E) : lower D hp X Y = D.slice p X Y := rfl

/-- The transition formula for the components of complex tensors. -/
theorem complex_transition {V ι κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (b : Basis ι ℝ V) (c : Basis κ ℝ V) (F : ComplexTensor V r s)
    (I : Tensor.Index κ r s) :
    complexComponents c F I = ∑ K : Tensor.Index ι r s,
      (((∏ i, transition b c (I.1 i) (K.1 i)) * ∏ j, transition c b (K.2 j) (I.2 j) : ℝ) : ℂ) *
        complexComponents b F K := by
  have key (G : Tensor V r s) : Tensor.components c r s G I = ∑ K : Tensor.Index ι r s,
      ((∏ i, transition b c (I.1 i) (K.1 i)) * ∏ j, transition c b (K.2 j) (I.2 j)) *
        Tensor.components b r s G K :=
    (Tensor.components_transition b c G I.1 I.2).trans (Fintype.sum_prod_type
      fun K : (Fin r → ι) × (Fin s → ι) => ((∏ i, transition b c (I.1 i) (K.1 i)) *
        ∏ j, transition c b (K.2 j) (I.2 j)) * Tensor.components b r s G K).symm
  refine Complex.ext ?_ ?_
  · rw [Complex.re_sum]
    exact (key F.1).trans (Finset.sum_congr rfl fun K _ => (Complex.re_ofReal_mul _
      (complexComponents b F K)).symm)
  · rw [Complex.im_sum]
    exact (key F.2).trans (Finset.sum_congr rfl fun K _ => (Complex.im_ofReal_mul _
      (complexComponents b F K)).symm)

/-- The components of the tensors of a fixed type. -/
abbrev Array (r s : ℕ) : Type := EuclideanSpace ℂ (Tensor.Index (Fin 3) r s)

namespace SliceFrame

variable [MeasurableSpace M] [MeasurableSpace E] (e e' : SliceFrame D)

/-- The components of a slice vector. -/
def vector (p : ℝ × M) (w : E) : Space := WithLp.toLp 2 fun i => D.slice p w (e.basis p i)

/-- The components of a complex tensor. -/
def tensor (p : ℝ × M) (T : ComplexTensor E r s) : Array r s :=
  WithLp.toLp 2 (complexComponents (e.basis p) T)

theorem vector_coord (hp : p.1 ∈ J.carrier) (w : E) (i : Fin 3) :
    e.vector p w i = (e.basis p).repr w i := (e.ortho p hp).coord w i

/-- The square sum of the components of a vector is its metric length. -/
theorem vector_norm (hp : p.1 ∈ J.carrier) (w : E) : ‖e.vector p w‖ = D.length p w := by
  rw [EuclideanSpace.norm_eq,NormalSlab.length]
  congr 1
  refine Eq.trans ?_ ((e.ortho p hp).squared w).symm
  exact Finset.sum_congr rfl fun i _ => by rw [vector_coord e hp,Real.norm_eq_abs,sq_abs]

/-- The square sum of the components of a tensor is the Hermitian extension of its metric norm,
which does not depend on the frame. -/
theorem tensor_norm (hp : p.1 ∈ J.carrier) (T : ComplexTensor E r s) :
    ‖e.tensor p T‖ = complexMetricNorm (lower D hp) T := by
  rw [EuclideanSpace.norm_eq,Tensor.complexMetricNorm_ortho (b := e.basis p)
    (L := lower D hp) (e.ortho p hp)]
  rfl

/-- The matrix which takes the components in the frame `e` to those in the frame `e'`. -/
def matrix (p : ℝ × M) (a b : Fin 3) : ℝ := D.slice p (e.basis p b) (e'.basis p a)

theorem vector_change (hp : p.1 ∈ J.carrier) (w : E) (a : Fin 3) :
    e'.vector p w a = ∑ b, e.matrix e' p a b * e.vector p w b := by
  have h : (D.slice p).toBilinForm.flip (e'.basis p a) w =
      ∑ b, (e.basis p).repr w b * (D.slice p).toBilinForm.flip (e'.basis p a) (e.basis p b) := by
    conv_lhs => rw [← (e.basis p).sum_repr w]
    simp only [map_sum,map_smul,smul_eq_mul]
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [vector_coord e hp]
  exact mul_comm _ _

theorem matrix_columns (hp : p.1 ∈ J.carrier) : Columns (e.matrix e' p) := fun b c => by
  have h := e'.vector_change e' hp (e.basis p b)
  have h1 : D.slice p (e.basis p b) (e.basis p c) =
      ∑ a, (e'.basis p).repr (e.basis p b) a * D.slice p (e'.basis p a) (e.basis p c) := by
    have h2 : (D.slice p).toBilinForm.flip (e.basis p c) (e.basis p b) =
        ∑ a, (e'.basis p).repr (e.basis p b) a *
          (D.slice p).toBilinForm.flip (e.basis p c) (e'.basis p a) := by
      conv_lhs => rw [← (e'.basis p).sum_repr (e.basis p b)]
      simp only [map_sum,map_smul,smul_eq_mul]
    exact h2
  refine Eq.trans ?_ (h1.symm.trans (e.ortho p hp b c))
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [slice_symm D hp (e'.basis p a),← (e'.ortho p hp).coord (e.basis p b) a]
  rfl

theorem tensor_columns (hp : p.1 ∈ J.carrier) (r s : ℕ) :
    Columns fun I K : Tensor.Index (Fin 3) r s =>
      slots r (e.matrix e' p) I.1 K.1 * slots s (e.matrix e' p) I.2 K.2 :=
  ((e.matrix_columns e' hp).slots r).prod ((e.matrix_columns e' hp).slots s)

theorem tensor_change (hp : p.1 ∈ J.carrier) (T : ComplexTensor E r s) :
    e'.tensor p T = turn (e.tensor_columns e' hp r s) (e.tensor p T) := by
  have h1 (a b) : transition (e.basis p) (e'.basis p) a b = e.matrix e' p a b := by
    rw [transition_apply,Basis.dualBasis_apply,← (e'.ortho p hp).coord]
    rfl
  have h2 (a b) : transition (e'.basis p) (e.basis p) b a = e.matrix e' p a b := by
    rw [transition_apply,Basis.dualBasis_apply,← (e.ortho p hp).coord]
    exact slice_symm D hp _ _
  ext I
  refine (complex_transition (e.basis p) (e'.basis p) T I).trans ?_
  rw [turn_apply]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [h1,h2]
  rfl

/-- The change of frame on the components of `w^{⊗k} ⊗ H`. It depends only on the point, the two
frames and the tensor types, and it preserves lengths. -/
def change (hp : p.1 ∈ J.carrier) (k r s : ℕ) :
    PiLp 2 (fun _ : Fin k → Fin 3 => Array r s) →ₗᵢ[ℂ] PiLp 2 fun _ : Fin k → Fin 3 => Array r s :=
  (turn ((e.matrix_columns e' hp).slots k)).comp (values _ (turn (e.tensor_columns e' hp r s)))

theorem change_power (hp : p.1 ∈ J.carrier) (k : ℕ) (w : E) (T : ComplexTensor E r s) :
    e.change e' hp k r s (power k (e.vector p w) (e.tensor p T)) =
      power k (e'.vector p w) (e'.tensor p T) := by
  rw [tensor_change e e' hp]
  exact turn_power (e.matrix_columns e' hp) _ (e.vector_change e' hp w) _

end SliceFrame

section Borel

variable [MeasurableSpace M] [MeasurableSpace E] [MeasurableSpace Ω]

variable (J) in
/-- A family of complex tensors on the slices which is Borel jointly in the point of the slab and a
parameter. The components are taken in every smooth chart. -/
def BorelTensor (B : Set Ω) (H : ℝ × M → Ω → ComplexTensor E r s) : Prop :=
  ∀ χ, ∀ hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ (b : Basis (Fin 3) ℝ E) (I : Tensor.Index (Fin 3) r s),
    Measurable fun z : ↥((J.carrier ×ˢ χ.source) ×ˢ B) =>
      complexComponents (coordinateBasis hχ z.property.1.2 b) (H z.val.1 z.val.2) I

variable [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] {B : Set Ω}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
/-- Measurability on the slab can be checked in every chart. -/
theorem borel_of_charts {Z : Type*} [MeasurableSpace Z] {F : (ℝ × M) × Ω → Z}
    (h : ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, Measurable (((J.carrier ×ˢ χ.source) ×ˢ B).restrict F)) :
    Measurable ((space J M ×ˢ B).restrict F) := by
  obtain ⟨S,hS,hU⟩ := TopologicalSpace.countable_cover_nhds
    fun x : M => (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  haveI := hS.to_subtype
  refine Hilbert.Sections.measurable_cover
    (fun y : S => {z : ↥(space J M ×ˢ B) | z.val.1.2 ∈ (chartAt E y.val).source}) (fun y =>
      (measurable_snd.comp (measurable_fst.comp measurable_subtype_coe))
        (chartAt E y.val).open_source.measurableSet) (fun z => ?_) fun y => ?_
  · have hz : z.val.1.2 ∈ ⋃ y ∈ S, (chartAt E y).source := hU.symm ▸ mem_univ _
    obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp hz
    exact ⟨⟨y,hy⟩,hx⟩
  · have hm : Measurable fun z : {z : ↥(space J M ×ˢ B) | z.val.1.2 ∈ (chartAt E y.val).source} =>
        (⟨z.val.val,⟨⟨z.val.property.1.1,z.property⟩,z.val.property.2⟩⟩ :
          ↥((J.carrier ×ˢ (chartAt E y.val).source) ×ˢ B)) :=
      (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    exact (h _ (chart_mem_maximalAtlas y.val)).comp hm

variable [BorelSpace E]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [SecondCountableTopology M] [BorelSpace E] [MeasurableSpace E] in
private theorem spatial_borel {χ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (B : Set Ω) :
    Measurable fun z : ↥((J.carrier ×ˢ χ.source) ×ˢ B) => D.spatialIn χ (coords χ z.val.1) := by
  have h2 : ContinuousOn (D.spatialIn χ) (J.carrier ×ˢ χ.target) := fun z hz =>
    (D.smooth_spatialIn hz hχ).continuousWithinAt.mono fun w hw => ⟨hw.1,mem_univ _⟩
  have h3 : Continuous fun q : ↥(J.carrier ×ˢ χ.source) => D.spatialIn χ (coords χ q.val) :=
    h2.comp_continuous ((continuous_fst.comp continuous_subtype_val).prodMk
      (χ.continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val)
        fun q => q.property.2)) fun q => ⟨q.property.1,χ.map_source q.property.2⟩
  have hm : Measurable fun z : ↥((J.carrier ×ˢ χ.source) ×ˢ B) =>
      (⟨z.val.1,z.property.1⟩ : ↥(J.carrier ×ˢ χ.source)) :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk
  exact h3.measurable.comp hm

variable {B : Set Ω} (e : SliceFrame D)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [SecondCountableTopology M] in
/-- The slice pairing of two Borel vectors is Borel in every chart. -/
private theorem pair_borel {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {Y Z : (ℝ × M) × Ω → E}
    (hY : Measurable (((J.carrier ×ˢ χ.source) ×ˢ B).restrict
      fun z => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ z.1.2 : E →L[ℝ] E) (Y z)))
    (hZ : Measurable (((J.carrier ×ˢ χ.source) ×ˢ B).restrict
      fun z => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ z.1.2 : E →L[ℝ] E) (Z z))) :
    Measurable (((J.carrier ×ˢ χ.source) ×ˢ B).restrict fun z => D.slice z.1 (Y z) (Z z)) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : ProperSpace (E →L[ℝ] ℝ) := FiniteDimensional.proper_real (E →L[ℝ] ℝ)
  haveI : ProperSpace (E →L[ℝ] E →L[ℝ] ℝ) :=
    FiniteDimensional.proper_real (E →L[ℝ] E →L[ℝ] ℝ)
  have key : Measurable fun z : ↥((J.carrier ×ˢ χ.source) ×ˢ B) =>
      D.spatialIn χ (coords χ z.val.1) ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ z.val.1.2 : E →L[ℝ] E) (Y z.val))
        ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ z.val.1.2 : E →L[ℝ] E) (Z z.val)) :=
    ContinuousLinearMap.measurable_apply₂.comp ((ContinuousLinearMap.measurable_apply₂.comp
      ((spatial_borel hχ B).prodMk hY)).prodMk hZ)
  refine Eq.mp (congrArg Measurable (funext fun z => ?_)) key
  have h := D.spatialIn_coords hχ z.property.1.2 (Y z.val) (Z z.val)
  rw [differential_apply,differential_apply] at h
  exact h

omit [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [BorelSpace E] in
private theorem frame_borel {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (B : Set Ω) (i : Fin 3) : Measurable (((J.carrier ×ˢ χ.source) ×ˢ B).restrict
      fun z => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ z.1.2 : E →L[ℝ] E) (e.basis z.1 i)) := by
  have hm : Measurable fun z : ↥((J.carrier ×ˢ χ.source) ×ˢ B) =>
      (⟨z.val.1,z.property.1⟩ : ↥(J.carrier ×ˢ χ.source)) :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk
  exact (e.borel i χ hχ).comp hm

/-- The components of a Borel vector are Borel. -/
theorem SliceFrame.vector_borel {Y : ℝ × M → Ω → E} (hY : BorelVector J B Y) :
    Measurable ((space J M ×ˢ B).restrict fun z => e.vector z.1 (Y z.1 z.2)) := by
  refine borel_of_charts (E := E) fun χ hχ => ?_
  exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i =>
    pair_borel hχ (Y := fun z => Y z.1 z.2) (hY χ hχ) (frame_borel e hχ B i))

/-- The components of a Borel tensor are Borel. -/
theorem SliceFrame.tensor_borel {H : ℝ × M → Ω → ComplexTensor E r s} (hH : BorelTensor J B H) :
    Measurable ((space J M ×ˢ B).restrict fun z => e.tensor z.1 (H z.1 z.2)) := by
  refine borel_of_charts (E := E) fun χ hχ => ?_
  let b : Basis (Fin 3) ℝ E := finBasisOfFinrankEq ℝ E D.dimension
  let c (z : ↥((J.carrier ×ˢ χ.source) ×ˢ B)) : Basis (Fin 3) ℝ E :=
    coordinateBasis hχ z.property.1.2 b
  have hb (i : Fin 3) : Measurable (((J.carrier ×ˢ χ.source) ×ˢ B).restrict fun z =>
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ z.1.2 : E →L[ℝ] E) (e.basis z.1 i)) := frame_borel e hχ B i
  have h1 (a i : Fin 3) : Measurable fun z : ↥((J.carrier ×ˢ χ.source) ×ˢ B) =>
      transition (c z) (e.basis z.val.1) a i := by
    haveI : ProperSpace E := FiniteDimensional.proper_real E
    haveI : ProperSpace (E →L[ℝ] ℝ) := FiniteDimensional.proper_real (E →L[ℝ] ℝ)
    haveI : ProperSpace (E →L[ℝ] E →L[ℝ] ℝ) :=
      FiniteDimensional.proper_real (E →L[ℝ] E →L[ℝ] ℝ)
    refine Eq.mp (congrArg Measurable (funext fun z => ?_))
      (ContinuousLinearMap.measurable_apply₂.comp ((ContinuousLinearMap.measurable_apply₂.comp
        ((spatial_borel (D := D) hχ B).prodMk (measurable_const (a := b i)))).prodMk (hb a)))
    have h := D.spatialIn_coords hχ z.property.1.2 (c z i) (e.basis z.val.1 a)
    refine Eq.trans (Eq.trans (congrArg₂ (fun u v : E => D.spatialIn χ (coords χ z.val.1) u v)
      ((differential hχ z.property.1.2).apply_symm_apply (b i)).symm rfl) h) ?_
    rw [transition_apply,Basis.dualBasis_apply]
    exact (e.ortho z.val.1 z.property.1.1).coord (c z i) a
  have h2 (a i : Fin 3) : Measurable fun z : ↥((J.carrier ×ˢ χ.source) ×ˢ B) =>
      transition (e.basis z.val.1) (c z) a i := by
    refine Eq.mp (congrArg Measurable (funext fun z => ?_))
      ((b.equivFunL.continuous.measurable.eval (a := a)).comp (hb i))
    rw [transition_apply,Basis.dualBasis_apply]
    rfl
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun I => ?_)
  have key : Measurable fun z : ↥((J.carrier ×ˢ χ.source) ×ˢ B) =>
      ∑ K : Tensor.Index (Fin 3) r s, (((∏ i, transition (c z) (e.basis z.val.1) (I.1 i) (K.1 i)) *
        ∏ j, transition (e.basis z.val.1) (c z) (K.2 j) (I.2 j) : ℝ) : ℂ) *
          complexComponents (c z) (H z.val.1 z.val.2) K :=
    Finset.measurable_sum _ fun K _ => (Complex.measurable_ofReal.comp
      ((Finset.measurable_prod _ fun i _ => h1 _ _).mul
        (Finset.measurable_prod _ fun j _ => h2 _ _))).mul (hH χ hχ b K)
  refine Eq.mp (congrArg Measurable (funext fun z => ?_)) key
  exact (complex_transition (c z) (e.basis z.val.1) (H z.val.1 z.val.2) I).symm

end Borel

end Curvature.TransportCap
