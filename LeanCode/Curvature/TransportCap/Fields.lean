import Curvature.Optical.PhaseSlab.Regular
import Curvature.TransportCap.Screens

/-!
# Borel fields of the point and the angle

The real geometric fields of Definition `st:fm139-1:transport-data` are smooth in product charts,
hence Borel jointly with the angle. Spatial tensors and vectors are Borel if their components in
the smooth charts of the slice are Borel, and lengths of Borel tensors are Borel.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TransportCap

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.AngularGeometry.PositivePhase
open Optical.ClosedData (coords)
open Atlas (differential differential_apply coordinateBasis)
open Chart (Form Lin)
open Tensor (ComplexTensor complexComponents)

section Joint

variable {J : Time.Domain} {E M G A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

/-- A function on the part of the slab over a chart is continuous if it has smooth expressions in
the charts of the angles. -/
theorem chart_continuous {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {g : (ℝ × M) × A → F} (h : ∀ ψ (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A), ∃ f' : (ℝ × E) × G → F,
      (P.optics hχ hψ).Smooth f' ∧ ∀ p : ℝ × M, p.1 ∈ J.carrier → p.2 ∈ χ.source →
        ∀ θ ∈ ψ.source ∩ O, g (p,θ) = f' (coords χ p,ψ θ)) :
    ContinuousOn g ((J.carrier ×ˢ χ.source) ×ˢ O) := by
  rintro ⟨p,θ⟩ ⟨⟨hp,hx⟩,hθ⟩
  let ψ := chartAt G θ
  have ha : θ ∈ ψ.source := mem_chart_source G θ
  obtain ⟨f',hf,he⟩ := h ψ (chart_mem_maximalAtlas _)
  let c (q : (ℝ × M) × A) : (ℝ × E) × G := (coords χ q.1,ψ q.2)
  have hc : ContinuousAt c (p,θ) := by
    have h1 : ContinuousAt (coords χ) p := continuousAt_fst.prodMk
      ((χ.continuousAt hx).comp continuousAt_snd)
    exact ContinuousAt.prodMk (ContinuousAt.comp (g := coords χ) (f := Prod.fst) (x := (p,θ))
      h1 continuousAt_fst) (ContinuousAt.comp (g := ψ) (f := Prod.snd) (x := (p,θ))
        (ψ.continuousAt ha) continuousAt_snd)
  let U : Set ((ℝ × M) × A) := univ ×ˢ ψ.source
  have hn : U ∈ 𝓝 (p,θ) := (isOpen_univ.prod ψ.open_source).mem_nhds ⟨mem_univ _,ha⟩
  have hm : MapsTo c (((J.carrier ×ˢ χ.source) ×ˢ O) ∩ U)
      (P.optics hχ (chart_mem_maximalAtlas θ)).R :=
    fun q hq => P.mem_chart hq.1.1.1 hq.1.1.2 ⟨hq.2.2,hq.1.2⟩
  have h1 : ContinuousWithinAt (f' ∘ c) (((J.carrier ×ˢ χ.source) ×ˢ O) ∩ U) (p,θ) :=
    ContinuousWithinAt.comp (g := f') (f := c) (x := (p,θ))
      (t := (P.optics hχ (chart_mem_maximalAtlas θ)).R)
      (hf.continuousOn _ (P.mem_chart hp hx ⟨ha,hθ⟩)) hc.continuousWithinAt hm
  exact (h1.congr (fun q hq => he q.1 hq.1.1.1 hq.1.1.2 q.2 ⟨hq.2.2,hq.1.2⟩)
    (he p hp hx θ ⟨ha,hθ⟩)).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hn)

/-- The null expansion is smooth in the point and the angle. -/
theorem joint_tau : P.JointFunction (tau P) :=
  PositivePhase.JointFunction.of fun _ hψ => ⟨_,fun _ hθ => comp_tau hψ hθ⟩

theorem joint_d : P.JointFunction fun p θ => (P.jet p θ).d :=
  PositivePhase.JointFunction.of fun _ hψ => ⟨_,fun _ hθ => comp_d hψ hθ⟩

section Borel

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace A]
    [BorelSpace A] [SecondCountableTopology A]

variable {P} in
/-- Jointly smooth functions are jointly Borel. -/
theorem joint_borel [MeasurableSpace F] [BorelSpace F] {f : ℝ × M → A → F}
    (hf : P.JointFunction f) : Measurable ((space J M ×ˢ O).restrict (Function.uncurry f)) :=
  (continuousOn_iff_continuous_restrict.mp (joint_continuousOn hf)).measurable

variable [MeasurableSpace E] [BorelSpace E]

/-- The normal vector is a jointly Borel spatial vector. -/
theorem borel_normal : BorelVector J O (Optical.PhaseSlab.normal P) := fun χ hχ => by
  let g (z : (ℝ × M) × A) : E := (frame χ z.1 (P.N z.1 z.2)).2
  have hg : ContinuousOn g ((J.carrier ×ˢ χ.source) ×ˢ O) := chart_continuous P hχ
    fun ψ hψ => ⟨fun q => ((P.optics hχ hψ).N q).2,?_,fun p hp hx θ hθ => ?_⟩
  · exact (continuousOn_iff_continuous_restrict.mp hg).measurable
  · exact Patch.Smooth.clm (.snd ℝ ℝ E) LocalOptics.smooth_N
  · exact congrArg Prod.snd ((comp_N (P := P) hψ hθ).value χ hχ p hp hx)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The spatial slots of a form with smooth expressions are Borel. -/
theorem borel_slots {F : ℝ × M → A → Form (ℝ × E)} (h : ∀ χ (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) ψ
    (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A), ∃ f' : (ℝ × E) × G → Form (ℝ × E),
      (P.optics hχ hψ).Smooth f' ∧ ∀ p : ℝ × M, p.1 ∈ J.carrier → p.2 ∈ χ.source →
        ∀ θ ∈ ψ.source ∩ O, ∀ X Y, F p θ X Y =
          f' (coords χ p,ψ θ) (frame χ p X) (frame χ p Y)) :
    BorelTensor J O fun p θ => spatial (F p θ) := fun χ hχ b I => by
  let g (z : (ℝ × M) × A) : ℝ := F z.1 z.2
    ((frame χ z.1).inverse (0,b (I.2 0))) ((frame χ z.1).inverse (0,b (I.2 1)))
  have hg : ContinuousOn g ((J.carrier ×ˢ χ.source) ×ˢ O) := chart_continuous P hχ fun ψ hψ => by
    obtain ⟨f',hf,he⟩ := h χ hχ ψ hψ
    refine ⟨fun q => f' q (0,b (I.2 0)) (0,b (I.2 1)),(hf.at _).at _,fun p hp hx θ hθ => ?_⟩
    change F p θ _ _ = _
    rw [he p hp hx θ hθ,frame_inverse hχ hx,frame_inverse hχ hx]
  refine Eq.mp (congrArg Measurable (funext fun z => ?_))
    (Complex.measurable_ofReal.comp (continuousOn_iff_continuous_restrict.mp hg).measurable)
  have hx := z.property.1.2
  have hi (i : Fin 3) : (frame χ z.val.1).inverse (0,b i) = (0,coordinateBasis hχ hx b i) := by
    have h1 : frame χ z.val.1 (0,coordinateBasis hχ hx b i) = (0,b i) := by
      rw [frame_apply hχ hx]
      exact Prod.ext rfl ((differential hχ hx).apply_symm_apply (b i))
    exact (congrArg (frame χ z.val.1).inverse h1.symm).trans (inverse_frame hχ hx _)
  let c : Basis (Fin 3) ℝ E := coordinateBasis hχ hx b
  have hs : complexComponents c (spatial (F z.val.1 z.val.2)) I =
      (F z.val.1 z.val.2 (0,c (I.2 0)) (0,c (I.2 1)) : ℂ) := spatial_components c _ I
  refine Eq.trans ?_ hs.symm
  exact congrArg₂ (fun X Y : ℝ × E => (F z.val.1 z.val.2 X Y : ℂ)) (hi _) (hi _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The null second form is jointly Borel. -/
theorem borel_chi : BorelTensor J O (chiSlots P) := borel_slots P fun _ hχ _ hψ =>
  ⟨fun q => ((P.optics hχ hψ).jet q).chi,LocalOptics.smooth_chi,fun _ hp hx _ hθ =>
    (P.jet_chart hχ hψ hp hx hθ).chi⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem borel_screen : BorelTensor J O (screenSlots P) := borel_slots P fun _ hχ _ hψ =>
  ⟨fun q => ((P.optics hχ hψ).jet q).gamma,
    LocalOptics.smooth_screen (P.optics hχ hψ).toLocalMetric.smooth_metric,fun _ hp hx _ hθ =>
      (P.jet_chart hχ hψ hp hx hθ).gamma⟩

end Borel

end Joint

section Closure

variable {J : Time.Domain} {E M Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M]
    [MeasurableSpace Ω] {r s : ℕ} {B : Set Ω} {H H' : ℝ × M → Ω → ComplexTensor E r s}

omit [FiniteDimensional ℝ E] in
theorem components_combine (b : Basis (Fin 3) ℝ E) (x y : ℝ) (T T' : ComplexTensor E r s)
    (I : Tensor.Index (Fin 3) r s) : complexComponents b (x • T + y • T') I =
      x * complexComponents b T I + y * complexComponents b T' I := by
  have h := congrArg (fun a : Array r s => a I) (map_add (arrayMap b r s) (x • T) (y • T'))
  rw [map_smul,map_smul] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- Combinations of Borel tensors with Borel coefficients are Borel. -/
theorem BorelTensor.combine (hH : BorelTensor J B H) (hH' : BorelTensor J B H')
    {x y : (ℝ × M) × Ω → ℝ} (hx : Measurable ((space J M ×ˢ B).restrict x))
    (hy : Measurable ((space J M ×ˢ B).restrict y)) :
    BorelTensor J B fun p θ => x (p,θ) • H p θ + y (p,θ) • H' p θ := fun χ hχ b I => by
  let i (z : ↥((J.carrier ×ˢ χ.source) ×ˢ B)) : ↥(space J M ×ˢ B) :=
    ⟨z.val,⟨z.property.1.1,mem_univ _⟩,z.property.2⟩
  have hi : Measurable i := measurable_subtype_coe.subtype_mk
  refine Eq.mp (congrArg Measurable (funext fun z => ?_))
    (((Complex.measurable_ofReal.comp (hx.comp hi)).mul (hH χ hχ b I)).add
      ((Complex.measurable_ofReal.comp (hy.comp hi)).mul (hH' χ hχ b I)))
  exact (components_combine (E := E) (coordinateBasis hχ z.property.1.2 b) _ _ _ _ _).symm

omit [FiniteDimensional ℝ E] in
theorem BorelTensor.sub (hH : BorelTensor J B H) (hH' : BorelTensor J B H') :
    BorelTensor J B fun p θ => H p θ - H' p θ := by
  have h := hH.combine hH' (x := fun _ => 1) (y := fun _ => -1) measurable_const measurable_const
  refine Eq.mp (congrArg _ (funext fun p => funext fun θ => ?_)) h
  rw [one_smul,neg_one_smul ℝ (H' p θ),sub_eq_add_neg]

omit [FiniteDimensional ℝ E] in
/-- A change of the parameter by a Borel map preserves Borel tensors. -/
theorem BorelTensor.change {Ω' : Type*} [MeasurableSpace Ω'] {B' : Set Ω'} {j : Ω' → Ω}
    (hH : BorelTensor J B H) (hj : Measurable j) (hB : MapsTo j B' B) :
    BorelTensor J B' fun p ϑ => H p (j ϑ) := by
  intro χ hχ b I
  let i (z : ↥((J.carrier ×ˢ χ.source) ×ˢ B')) : ↥((J.carrier ×ˢ χ.source) ×ˢ B) :=
    ⟨(z.val.1,j z.val.2),z.property.1,hB z.property.2⟩
  have hi : Measurable i := ((measurable_fst.comp measurable_subtype_coe).prodMk
    (hj.comp (measurable_snd.comp measurable_subtype_coe))).subtype_mk
  let f (z : ↥((J.carrier ×ˢ χ.source) ×ˢ B)) : ℂ :=
    complexComponents (coordinateBasis hχ z.property.1.2 b) (H z.val.1 z.val.2) I
  have hf : Measurable f := hH χ hχ b I
  have hc : Measurable fun z => f (i z) := hf.comp hi
  exact hc

omit [FiniteDimensional ℝ E] in
/-- A Borel tensor at a fixed angle is Borel. -/
theorem BorelTensor.section {Ω' : Type*} [MeasurableSpace Ω'] {B' : Set Ω'}
    (hH : BorelTensor J B H) {θ : Ω} (hθ : θ ∈ B) : BorelTensor J B' fun p (_ : Ω') => H p θ :=
  hH.change (j := fun _ => θ) measurable_const fun _ _ => hθ

omit [FiniteDimensional ℝ E] in
theorem BorelTensor.mono (hH : BorelTensor J B H) {B' : Set Ω} (hB : B' ⊆ B) :
    BorelTensor J B' H := hH.change measurable_id hB

variable [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace E]
    [BorelSpace E] (D : NormalSlab J E M)

/-- The length of a Borel tensor is Borel. -/
theorem BorelTensor.length (hH : BorelTensor J B H) : Measurable
    ((space J M ×ˢ B).restrict fun z => tensorLength D z.1 (H z.1 z.2)) := by
  obtain ⟨e⟩ := exists_frame D
  refine Eq.mp (congrArg Measurable (funext fun z => ?_)) (e.tensor_borel hH).norm
  exact tensor_length e z.property.1.1 _

omit [MeasurableSpace E] [BorelSpace E] in
theorem BorelTensor.length_at (hH : BorelTensor J B H) {θ : Ω} (hθ : θ ∈ B) :
    Measurable ((space J M).restrict fun p => tensorLength D p (H p θ)) := by
  borelize E
  let i (p : ↥(space J M)) : ↥(space J M ×ˢ B) := ⟨(p.val,θ),p.property,hθ⟩
  have hi : Measurable i := (measurable_subtype_coe.prodMk measurable_const).subtype_mk
  exact (hH.length D).comp hi

end Closure

end Curvature.TransportCap
