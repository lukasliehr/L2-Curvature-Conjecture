import Curvature.Hilbert.Sections
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Borel sections of a bundle of linear maps

For `st:fm039-1:closed-gradient-form`, measurable sections of the actual
hom bundle are equivalent to measurable values in every slot of one
fixed Borel orthonormal frame. Work on a countable cover by simultaneous
trivializations. No continuity of the Borel frame is used.
-/

open Filter MeasureTheory Set Bundle FiberBundle Module TopologicalSpace
open scoped Bundle InnerProductSpace

noncomputable section

namespace Curvature.Heat.Hermitian

open Hilbert.Sections

variable {M E A : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [OpensMeasurableSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

private theorem measurable_linear {X : Type*} [MeasurableSpace X] {f : X → E →L[ℝ] A}
    (h : ∀ v, @Measurable X A inferInstance (borel _) (fun x => f x v)) :
    Measurable f := by
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  let e : (E →L[ℝ] A) ≃L[ℝ] (Fin (finrank ℝ E) → A) :=
    ((ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm).arrowCongr
      (1 : A ≃L[ℝ] A)).trans (ContinuousLinearEquiv.piRing _)
  have he : Measurable (fun x => e (f x)) := measurable_pi_lambda _ fun _ => h _
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    e.symm.continuous.measurable.comp he

variable {P : M → Type*} [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, NormedSpace ℝ (P x)]
    [FiberBundle A P] [VectorBundle ℝ A P]

omit [FiniteDimensional ℝ A] [VectorBundle ℝ A P] [NormedSpace ℝ A]
  [∀ x, NormedSpace ℝ (P x)] in
private theorem of_chart {s : ∀ x, P x} {W : M → Set M}
    (ho : ∀ a, IsOpen (W a)) (hc : ∀ a, a ∈ W a)
    (hw : ∀ a, W a ⊆ (trivializationAt A P a).baseSet)
    (hm : ∀ a, @Measurable (W a) A inferInstance (borel _)
      (fun x => (trivializationAt A P a (TotalSpace.mk' A x.val (s x.val))).2)) :
    MeasurableSection A s := by
  obtain ⟨J,hJ,hcover⟩ := isOpen_iUnion_countable W ho
  letI : Countable J := hJ.to_subtype
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  letI : MeasurableSpace (TotalSpace A P) := borel _
  letI : BorelSpace (TotalSpace A P) := ⟨rfl⟩
  refine measurable_cover (fun a : J => W a.val) (fun a => (ho a.val).measurableSet) ?_ ?_
  · intro x
    have hx : x ∈ ⋃ i ∈ J, W i := by rw [hcover]; exact mem_iUnion.mpr ⟨x,hc x⟩
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨i,hi⟩,hx'⟩
  · intro i
    let e := trivializationAt A P i.val
    let t (x : W i.val) := (x.val, (e (TotalSpace.mk' A x.val (s x.val))).2)
    have ht : @Measurable (W i.val) (M × A) inferInstance (borel _) t :=
      (measurable_subtype_coe.prodMk (hm i.val)).mono le_rfl OpensMeasurableSpace.borel_le
    letI : MeasurableSpace (M × A) := borel _
    letI : BorelSpace (M × A) := ⟨rfl⟩
    have ht' : ∀ x, t x ∈ e.target := fun x => e.mem_target.mpr (hw i.val x.property)
    have hh := e.toOpenPartialHomeomorph.continuousOn_symm.restrict.measurable.comp
      (ht.subtype_mk (h := ht'))
    convert! hh using 1
    exact funext fun x => (e.symm_apply_mk_proj (x := TotalSpace.mk' A x.val (s x.val))
      (e.mem_source.mpr (hw i.val x.property))).symm

variable {T : M → Type*} [TopologicalSpace (TotalSpace E T)]
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
    [FiberBundle E T] [VectorBundle ℝ E T]
    {Z : ∀ x, T x →L[ℝ] P x} {v : ∀ x, T x} {d : ℕ}

omit [FiniteDimensional ℝ A] in
theorem measurable_apply (hZ : MeasurableSection (E →L[ℝ] A) Z) (hv : MeasurableSection E v) :
    MeasurableSection A (fun x => Z x (v x)) := by
  let e (a) := trivializationAt E T a
  let f (a) := trivializationAt A P a
  let t (a) := trivializationAt (E →L[ℝ] A) (fun x => T x →L[ℝ] P x) a
  let W (a) := (t a).baseSet
  refine of_chart (W := W) (fun a => (t a).open_baseSet)
    (fun a => mem_baseSet_trivializationAt _ _ _) (fun _ _ h => h.2) ?_
  intro a
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  have h₁ : Measurable (fun x : W a => (t a (TotalSpace.mk' _ x.val (Z x.val))).2) :=
    hZ.coordinates (t a)
  have h₂ : Measurable (fun x : W a => (e a (TotalSpace.mk' E x.val (v x.val))).2) :=
    (hv.coordinates (e a)).comp (measurable_subtype_coe.subtype_mk (h := fun x => x.property.1))
  have happ : Continuous (fun z : (E →L[ℝ] A) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hh := happ.measurable.comp (h₁.prodMk h₂)
  convert! hh using 1
  funext x
  have hx : x.val ∈ (e a).baseSet := x.property.1
  have hy : x.val ∈ (f a).baseSet := x.property.2
  change (f a (TotalSpace.mk' A x.val _)).2 =
    ContinuousLinearMap.inCoordinates E T A P a x.val a x.val (Z x.val)
      ((e a).continuousLinearEquivAt ℝ x.val hx (v x.val))
  rw [ContinuousLinearMap.inCoordinates_eq hx hy, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The measured tangent basis used for the slots of bundle-valued covectors. -/
def basis (U : Frame E T d) (x : M) : OrthonormalBasis (Fin d) ℝ (T x) :=
  .ofRepr (U.iso x)

omit [FiniteDimensional ℝ E] [FiberBundle E T] [VectorBundle ℝ E T]
  [SecondCountableTopology M] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem basis_measurable (U : Frame E T d) (i : Fin d) :
    MeasurableSection E (fun x => basis U x i) := by
  simp only [basis, OrthonormalBasis.coe_ofRepr]
  exact U.measurable_fromCoords (measurable_const (a := EuclideanSpace.single i (1 : ℝ)))

/-- The reverse direction reconstructs the original hom-bundle section
in local coordinates from the values on the measured basis. -/
theorem measurable_hom_iff (U : Frame E T d) :
    MeasurableSection (E →L[ℝ] A) Z ↔
      ∀ i, MeasurableSection A (fun x => Z x (basis U x i)) := by
  refine ⟨fun h i => measurable_apply h (basis_measurable U i), ?_⟩
  intro h
  let e (a) := trivializationAt E T a
  let f (a) := trivializationAt A P a
  let t (a) := trivializationAt (E →L[ℝ] A) (fun x => T x →L[ℝ] P x) a
  let W (a) := (t a).baseSet
  refine of_chart (W := W) (fun a => (t a).open_baseSet)
    (fun a => mem_baseSet_trivializationAt _ _ _) (fun _ => Subset.rfl) ?_
  intro a
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  apply measurable_linear
  intro v
  have hc : Continuous (fun x : W a => TotalSpace.mk' E x.val ((e a).symm x.val v)) :=
    (e a).continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk continuous_const)
      (fun x => ⟨x.property.1, trivial⟩)
  have hu : Measurable (fun x : W a => U.iso x.val ((e a).symm x.val v)) :=
    U.forward.comp (hc.borel_measurable.mono OpensMeasurableSpace.borel_le le_rfl)
  let c (i : Fin d) (x : W a) := U.iso x.val ((e a).symm x.val v) i
  let s (i : Fin d) (x : W a) := (f a (TotalSpace.mk' A x.val (Z x.val (basis U x.val i)))).2
  have hs (i : Fin d) : Measurable (s i) :=
    ((h i).coordinates (f a)).comp
      (measurable_subtype_coe.subtype_mk (h := fun x => x.property.2))
  have hm : Measurable (fun x => ∑ i, c i x • s i x) :=
    Finset.measurable_fun_sum _ fun i _ =>
      ((EuclideanSpace.proj i : Model d →L[ℝ] ℝ).continuous.measurable.comp hu).smul (hs i)
  convert! hm using 1
  funext x
  have hx : x.val ∈ (e a).baseSet := x.property.1
  have hy : x.val ∈ (f a).baseSet := x.property.2
  change ContinuousLinearMap.inCoordinates E T A P a x.val a x.val (Z x.val) v = _
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hx]
  have hr : (e a).symm x.val v = ∑ i, c i x • basis U x.val i :=
    ((basis U x.val).sum_repr _).symm
  rw [hr, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, map_smul, Trivialization.continuousLinearMapAt_apply_of_mem _ _ hy]

end Curvature.Heat.Hermitian
