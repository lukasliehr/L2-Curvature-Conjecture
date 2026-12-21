import Curvature.Hilbert.Sections.Measurable
import Curvature.Geometry.Frames

/-!
# Borel orthonormal coordinates in a smooth vector bundle

For `st:fd006-1:measurable-frame`, orthonormalize smooth local frames on
their full domains and use the least covering index in a countable
subcover. The local coordinate maps act on the total space, so their
Borel measurability holds jointly in both variables, including at rank
zero. No reference measure enters the construction.
-/

open Filter MeasureTheory Set Bundle FiberBundle TopologicalSpace Module
open scoped Bundle ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert.Sections

variable {M : Type*} [TopologicalSpace M]

/-- Index the chosen subcover by a subtype. This includes empty bases. -/
private theorem select [SecondCountableTopology M] (W : M → Set M)
    (ho : ∀ x, IsOpen (W x)) (h : ∀ x, x ∈ W x) :
    ∃ S : Set M, S.Countable ∧ ∃ i : M → S, (∀ x, x ∈ W (i x).val) ∧
      ∀ a : S, MeasurableSet[borel M] {x | i x = a} := by
  classical
  obtain ⟨S,hS,hU⟩ := isOpen_iUnion_countable W ho
  letI : Countable S := hS.to_subtype
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat S
  let A (n : ℕ) := ⋃ a : S, ⋃ (_ : j a = n), W a.val
  have hc (x : M) : ∃ n, x ∈ A n := by
    have hx : x ∈ ⋃ i ∈ S, W i := by
      rw [hU]
      exact mem_iUnion.mpr ⟨x,h x⟩
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
    exact ⟨_,mem_iUnion₂.mpr ⟨⟨i,hi⟩,rfl,hx'⟩⟩
  choose i he hi using fun x => mem_iUnion₂.mp (Nat.find_spec (hc x))
  refine ⟨S,hS,i,hi,fun a => ?_⟩
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  have hh : {x | i x = a} = (fun x => Nat.find (hc x)) ⁻¹' {j a} := by
    ext x
    change i x = a ↔ Nat.find (hc x) = j a
    rw [← he x,hj.eq_iff]
  rw [hh,preimage_find_eq_disjointed]
  exact MeasurableSet.disjointed
    (fun n => (isOpen_iUnion fun a : S => isOpen_iUnion fun _ : j a = n => ho a.val).measurableSet) _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {m : ℕ}

private def read (w : Fin m → ∀ x, V x) (z : TotalSpace F V) : Model m :=
  WithLp.toLp 2 fun i => ⟪w i z.1,z.2⟫

private def write (F : Type*) (w : Fin m → ∀ x, V x) (z : M × Model m) : TotalSpace F V :=
  TotalSpace.mk' F z.1 (∑ i, z.2 i • w i z.1)

private theorem read_continuous [IsContinuousRiemannianBundle F V]
    {W : Set M} {w : Fin m → ∀ x, V x}
    (hw : ∀ i, ContinuousOn (fun x => TotalSpace.mk' F x (w i x)) W) :
    ContinuousOn (read (F := F) w) ((π F V) ⁻¹' W) := by
  apply Continuous.comp_continuousOn (PiLp.continuous_toLp 2 _)
  apply continuousOn_pi.mpr
  intro i
  exact ContinuousOn.inner_bundle (b := π F V) (v := fun z => w i z.1) (w := fun z => z.2)
    ((hw i).comp (continuous_proj F V).continuousOn fun _ hz => hz) continuousOn_id

private theorem write_continuous (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {w : Fin m → ∀ x, V x}
    (hw : ∀ i, ContinuousOn (fun x => TotalSpace.mk' F x (w i x)) e.baseSet) :
    ContinuousOn (write F w) (Prod.fst ⁻¹' e.baseSet) := by
  let c (i : Fin m) (x : M) := (e (TotalSpace.mk' F x (w i x))).2
  have hc (i) : ContinuousOn (c i) e.baseSet :=
    e.continuousOn.snd.comp (hw i) (fun _ hx => e.mem_source.mpr hx)
  let a (z : M × Model m) := (z.1,∑ i, z.2 i • c i z.1)
  have ha : ContinuousOn a (Prod.fst ⁻¹' e.baseSet) := by
    refine continuous_fst.continuousOn.prodMk (continuousOn_finsetSum _ fun i _ => ?_)
    exact ((EuclideanSpace.proj i : Model m →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn.smul
      ((hc i).comp continuous_fst.continuousOn fun _ hz => hz)
  have h := e.toOpenPartialHomeomorph.continuousOn_symm.comp ha (fun _ hz => e.mem_target.mpr hz)
  refine h.congr fun z hz => ?_
  have hmem : z.1 ∈ e.baseSet := hz
  have he := e.symm_apply_mk_proj (x := write F w z) (e.mem_source.mpr hmem)
  apply he.symm.trans
  have he' : (e (write F w z)).2 = ∑ i, z.2 i • c i z.1 := by
    simp only [write,c,← e.continuousLinearMapAt_apply_of_mem ℝ hmem,map_sum,map_smul]
  rw [he']
  rfl

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [SecondCountableTopology M]
    [ContMDiffVectorBundle ∞ F V I] [hmetric : IsContMDiffRiemannianBundle I ∞ F V]

include I hmetric in
/-- Every smooth bundle of constant rank m with smooth positive fibre
metric admits one Borel family of surjective linear isometries. -/
theorem measurable_frame (b : Basis (Fin m) ℝ F) : Nonempty (Frame F V m) := by
  classical
  obtain ⟨g,hg,hge⟩ := hmetric.exists_contMDiff
  letI : IsContinuousRiemannianBundle F V := ⟨g,hg.continuous,hge⟩
  let e (x : M) := trivializationAt F V x
  let w (a : M) := orthonormalizedFrame ((e a).localFrame b)
  have hw (a : M) : IsLocalFrameOn I F ∞ (w a) (e a).baseSet ∧
      ∀ x ∈ (e a).baseSet, Orthonormal ℝ (fun i => w a i x) :=
    orthonormalize_frame ((e a).isLocalFrameOn_localFrame_baseSet I ∞ b)
  have hc (a : M) (i : Fin m) :
      ContinuousOn (fun x => TotalSpace.mk' F x (w a i x)) (e a).baseSet :=
    ((hw a).1.contMDiffOn i).continuousOn
  obtain ⟨S,hS,i,hcover,hmeas⟩ := select (fun a => (e a).baseSet)
    (fun a => (e a).open_baseSet) (fun a => mem_baseSet_trivializationAt F V a)
  letI : Countable S := hS.to_subtype
  let C (a : S) := {x | i x = a}
  have hsub (a : S) : C a ⊆ (e a.val).baseSet := by
    intro x hx
    rw [← (show i x = a from hx)]
    exact hcover x
  let B (x : M) := OrthonormalBasis.mk ((hw (i x).val).2 x (hcover x))
    ((hw (i x).val).1.generating (hcover x))
  have hB (x : M) (k : Fin m) : B x k = w (i x).val k x := by
    simp only [B,OrthonormalBasis.coe_mk]
  refine ⟨⟨fun x => (B x).repr,?_,?_⟩⟩
  · have hm : @Measurable (TotalSpace F V) (Model m) (borel _) (borel _)
        (fun z => (B z.1).repr z.2) := by
      refine borel_of_pieces (fun a : S => (π F V) ⁻¹' C a)
        (fun a => (continuous_proj F V).borel_measurable (hmeas a))
        (fun z => ⟨i z.1,rfl⟩) (fun a => ?_)
      refine ((read_continuous (hc a.val)).mono (preimage_mono (hsub a))).congr ?_
      intro z hz
      apply PiLp.ext
      intro k
      rw [OrthonormalBasis.repr_apply_apply,hB,show i z.1 = a from hz]
      rfl
    exact hm.mono le_rfl (le_of_eq BorelSpace.measurable_eq)
  · refine borel_of_pieces (fun a : S => Prod.fst ⁻¹' C a)
      (fun a => continuous_fst.borel_measurable (hmeas a))
      (fun z => ⟨i z.1,rfl⟩) (fun a => ?_)
    refine ((write_continuous (e a.val) (hc a.val)).mono (preimage_mono (hsub a))).congr ?_
    intro z hz
    have hh := (B z.1).sum_repr ((B z.1).repr.symm z.2)
    rw [LinearIsometryEquiv.apply_symm_apply] at hh
    simp only [hB, show i z.1 = a from hz] at hh
    exact congrArg (TotalSpace.mk' F z.1) hh.symm

end Curvature.Hilbert.Sections
