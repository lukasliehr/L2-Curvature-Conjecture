import Curvature.ProductSlab.Atoms.Births
import Curvature.ProductSlab.CapSeries.PathWeak
import Curvature.ProductSlab.Impulse.Correction

/-!
# Paired birth representations of cut graph paths

For Lemma `st:fd161-2:cap-series`. For the path `Y(t) = A(t)k₀ + ∫_0^S χ_s(t)A(t)k(s) ds` of graph
impulse data the frame maps commute with the integral. Hence the frame fields of Y on a cylinder are
the integrals of the cut local maps over the paired births, with k₀ born at zero. On the open slab
these are the weak derivatives of the position of Y, which is the birth representation.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Impulse (FrameField ShortChart ShortData Slab along cutPath mask mask_of_le masked masked_ae)
open Restart.Completed (Graph ofFunction)
open Wave (Point)
open Wave.Normal

section Families

variable {α β X : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X]

theorem strong_sum {f : α → X} {g : β → X} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (Sum.elim f g) := by
  borelize X
  exact (hf.measurable.sumElim hg.measurable).stronglyMeasurable

variable {S : ℝ} {X : Type*} [NormedAddCommGroup X] {k₀ : X} {k : ℝ → X}

/-- The paired family with one initial coefficient born at zero and a coefficient at each time. -/
def paired (k₀ : X) (k : ℝ → X) : Births S → X := Sum.elim (fun _ => k₀) fun s => k s

theorem paired_measurable [SecondCountableTopology X] (hk : StronglyMeasurable k) :
    StronglyMeasurable (paired k₀ k : Births S → X) :=
  strong_sum stronglyMeasurable_const (hk.comp_measurable measurable_subtype_coe)

theorem paired_integrable (hk : Integrable k (stripTime 0 S)) :
    Integrable (paired k₀ k) (birthMeasure S) := by
  refine integrable_births.mpr ?_
  exact ((MeasurableEmbedding.subtype_coe measurableSet_Icc).integrable_map_iff).mp (by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,Subtype.range_coe]
    exact hk)

theorem paired_integral [CompleteSpace X] [NormedSpace ℝ X] (hk : Integrable k (stripTime 0 S)) :
    ∫ γ, paired k₀ k γ ∂birthMeasure S = k₀ + ∫ s, k s ∂stripTime 0 S :=
  (integral_births (paired_integrable hk)).trans
    (congrArg (k₀ + ·) (integral_subtype_comap measurableSet_Icc k))

end Families

section Masks

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {t : Y → ℝ}

theorem masked_real (ht : Measurable t) (s : ℝ) (g : Lp ℂ 2 μ) :
    masked ℝ t s g = masked ℂ t s g := by
  refine Lp.ext ?_
  filter_upwards [masked_ae (𝕜 := ℝ) ht s g,masked_ae (𝕜 := ℂ) ht s g] with y h₁ h₂
  rw [h₁,h₂]
  unfold mask
  split_ifs <;> simp

theorem masked_eq (ht : Measurable t) {s : ℝ} (g : Lp ℂ 2 μ) (h : ∀ᵐ y ∂μ, s ≤ t y) :
    masked ℂ t s g = g := by
  refine Lp.ext ?_
  filter_upwards [masked_ae (𝕜 := ℂ) ht s g,h] with y h₁ h₂
  rw [h₁,mask_of_le h₂,one_smul]

end Masks

theorem Product.cylinder_ae {S : ℝ} (P : Product S) (L : ℝ) :
    ∀ᵐ p ∂P.volumeOn (Impulse.cylinder S L), p ∈ Impulse.cylinder S L :=
  (P.volumeOn_ac _).ae_le (ae_restrict_mem (Impulse.cylinder_measurable S L))

section Path

variable {S : ℝ} {X : Type*} [NormedAddCommGroup X] {k₀ : X} {k : ℝ → X}

/-- The integral over the paired births, with the initial summand and the time integral. -/
theorem births_paired [NormedSpace ℝ X] {P : Product S} {L : ℝ}
    (T : X →L[ℝ] Lp ℂ 2 (P.volumeOn (Impulse.cylinder S L))) (hk : Integrable k (stripTime 0 S)) :
    Product.births T (paired k₀ k) =
      T k₀ + ∫ s, masked ℂ Prod.fst s (T (k s)) ∂stripTime 0 S := by
  have hp : ∀ᵐ p ∂P.volumeOn (Impulse.cylinder S L), (0:ℝ) ≤ p.1 :=
    (P.cylinder_ae L).mono fun p hp => hp.1.1
  have h₁ : masked ℝ Prod.fst 0 (T k₀) = T k₀ :=
    (masked_real measurable_fst 0 (T k₀)).trans (masked_eq measurable_fst (T k₀) hp)
  have h₂ : ∫ s : Icc 0 S, masked ℝ Prod.fst s.val (T (k s.val)) ∂intervalMeasure S =
      ∫ s, masked ℂ Prod.fst s (T (k s)) ∂stripTime 0 S :=
    (integral_subtype_comap measurableSet_Icc fun s => masked ℝ Prod.fst s (T (k s))).trans
      (integral_congr_ae (.of_forall fun s => masked_real measurable_fst s (T (k s))))
  exact (integral_births (Product.births_integrable T (paired_integrable hk)).1).trans
    (congrArg₂ (· + ·) h₁ h₂)

variable {Λ : ℝ} (G : Slab S Λ) {η : Ioc (0:ℝ) 1}

/-- The frame maps with values in the classes for the volume of the fixed-phase product. -/
def frameClass (L : ℝ) (F : FrameField) :
    C(Icc 0 S, Graph η) →L[ℂ] Lp ℂ 2 (G.product.volumeOn (Impulse.cylinder S L)) := G.frameMap L F

variable [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] {G} (D : Impulse.Data G η X)

/-- The path `Y(t) = A(t)k₀ + ∫_0^S χ_s(t)A(t)k(s) ds` on the whole prefix. -/
def pairedPath (k₀ : X) (k : ℝ → X) : C(Icc 0 S, Graph η) := D.path k₀ + cutPath D.A k

/-- The frame maps commute with the time integral of the cut paths. -/
theorem frameClass_cut (hk : Integrable k (stripTime 0 S)) (L : ℝ) (F : FrameField) :
    Integrable (fun s => masked ℂ Prod.fst s (frameClass G L F (D.path (k s)))) (stripTime 0 S) ∧
    frameClass G L F (cutPath D.A k) =
      ∫ s, masked ℂ Prod.fst s (frameClass G L F (D.path (k s))) ∂stripTime 0 S :=
  G.combine_cut L (fun V => V) (fun V p => (F.coeff G V p : ℂ)) D.orbits hk

/-- The frame fields of the path are the integrals of the cut frame fields of the pairs. -/
theorem births_frame (hk : Integrable k (stripTime 0 S)) {L : ℝ} (F : FrameField)
    {T : X →L[ℝ] Lp ℂ 2 (G.product.volumeOn (Impulse.cylinder S L))}
    (hT : ∀ k, T k = frameClass G L F (D.path k)) :
    Product.births T (paired k₀ k) = frameClass G L F (pairedPath D k₀ k) := by
  have h₁ : ∫ s, masked ℂ Prod.fst s (T (k s)) ∂stripTime 0 S = frameClass G L F (cutPath D.A k) :=
    (integral_congr_ae (.of_forall fun s => congrArg (masked ℂ Prod.fst s) (hT (k s)))).trans
      (frameClass_cut D hk L F).2.symm
  exact (births_paired T hk).trans ((congrArg₂ (· + ·) (hT k₀) h₁).trans
    ((frameClass G L F).map_add (D.path k₀) (cutPath D.A k)).symm)

/-- One function for a frame field of a path on all cylinders. -/
theorem exists_frame (F : FrameField) (z : C(Icc 0 S, Graph η)) : ∃ v : Point 3 → ℂ,
    ∀ L, v =ᵐ[G.product.volumeOn (Impulse.cylinder S L)] frameClass G L F z := by
  refine ⟨fun p => ∑ V, (F.coeff G V p : ℂ) • pathField G z V p,fun L => ?_⟩
  filter_upwards [G.frameMap_ae L F z,ae_all_iff.mpr fun V => pathField_ae G z V L] with p h₁ h₂
  refine Eq.trans ?_ h₁.symm
  exact Finset.sum_congr rfl fun V _ => congrArg _ (h₂ V)

end Path

section Atoms

variable {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] {D : AtomData P K X} {T : 𝓓'(openStrip 0 S, ℂ)} {k : X}
    {v : Point 3 → ℂ} {L : ℝ} {F : Lp ℂ 2 (P.volumeOn (Impulse.cylinder S L))}

/-- A local map of the atom data is given by the weak derivative of any realization. -/
theorem Realizes.first_eq (H : D.Realizes T k) {i : Fin 3}
    (hv : ∀ L, MemLp v 2 (P.volumeOn (Impulse.cylinder S L)))
    (he : along (P.smooth_frame i) T = ofFunction volume (openStrip 0 S) v)
    (hF : v =ᵐ[P.volumeOn (Impulse.cylinder S L)] F) : D.first L i k = F := by
  have e := AtomData.local_unique (fun L => (D.dP_square i 0 k L).1) hv ((H.first i).symm.trans he)
  exact Lp.ext ((D.dP_ae L i 0 k).1.symm.trans (EventuallyEq.trans
    ((Measure.absolutelyContinuous_of_le (P.volumeOn_mono (cylinder_strip L))).ae_le e) hF))

theorem Realizes.second_eq (H : D.Realizes T k) {i l : Fin 3}
    (hv : ∀ L, MemLp v 2 (P.volumeOn (Impulse.cylinder S L)))
    (he : along (P.smooth_frame i) (along (P.smooth_frame l) T) =
      ofFunction volume (openStrip 0 S) v)
    (hF : v =ᵐ[P.volumeOn (Impulse.cylinder S L)] F) : D.second L i l k = F := by
  have e := AtomData.local_unique (fun L => (D.dP_square i l k L).2) hv
    ((H.second i l).symm.trans he)
  exact Lp.ext ((D.dP_ae L i l k).2.symm.trans (EventuallyEq.trans
    ((Measure.absolutelyContinuous_of_le (P.volumeOn_mono (cylinder_strip L))).ae_le e) hF))

end Atoms

end Curvature.ProductSlab.FixedPhase

namespace Curvature.ProductSlab.Impulse.ShortData

open FixedPhase
open Restart.Completed (Graph ofFunction)
open Wave (Point)
open Wave.Normal

variable {S : ℝ} {D : ProductSlab.Data S} {Λ K ε M η N : ℝ} {h : ShortChart D Λ K ε M η N}
    {C_S Kb : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [SeparableSpace X] (P : ShortData h C_S Kb X)

/-- The local maps of the atom data are the frame maps of the impulse paths. -/
theorem atoms_first (k : X) (L : ℝ) (i : Fin 3) :
    P.atoms.first L i k = frameClass h.slab L (.first i) (P.impulse.path k) := by
  obtain ⟨v,hv⟩ := exists_frame (G := h.slab) (.first i) (P.impulse.path k)
  have he := path_first h.slab (P.impulse.path k) i hv
  rw [← P.impulse.position k] at he
  exact Realizes.first_eq (P.realizes k) (fun L => (memLp_congr_ae (hv L)).mpr (Lp.memLp _)) he
    (hv L)

theorem atoms_second (k : X) (L : ℝ) (i l : Fin 3) :
    P.atoms.second L i l k = frameClass h.slab L (.second i l) (P.impulse.path k) := by
  obtain ⟨v,hv⟩ := exists_frame (G := h.slab) (.second i l) (P.impulse.path k)
  have he := path_second h.slab (P.impulse.path k) i l hv
  rw [← P.impulse.position k] at he
  exact Realizes.second_eq (P.realizes k) (fun L => (memLp_congr_ae (hv L)).mpr (Lp.memLp _)) he
    (hv L)

/-- The position of the path of a paired family has the birth representation by this family. -/
theorem paired_representation {k₀ : X} {k : ℝ → X} (hk : StronglyMeasurable k)
    (hi : Integrable k (stripTime 0 S)) :
    P.atoms.BirthRepresentation
      (stripDist 0 S (graphPosition h.slab.lt.le (pairedPath P.impulse k₀ k))) (paired k₀ k) := by
  letI := UniformSpace.secondCountable_of_separable X
  have hh : Integrable (paired k₀ k) (birthMeasure S) := paired_integrable hi
  have hb (i l : Fin 3) (L : ℝ) := P.atoms.birth_ae hh (cylinder_compact S L) (cylinder_strip L) i l
  refine ⟨paired_measurable hk,hh.2,fun i => path_first h.slab _ i fun L => ?_,
    fun i l => path_second h.slab _ i l fun L => ?_⟩
  · have he := births_frame (k₀ := k₀) P.impulse hi (.first i) fun x => P.atoms_first x L i
    have hl := (hb i 0 L).1
    rw [(P.atoms.local_cylinder L i 0).1,he] at hl
    exact hl
  · have he := births_frame (k₀ := k₀) P.impulse hi (.second i l)
      fun x => P.atoms_second x L i l
    have hl := (hb i l L).2
    rw [(P.atoms.local_cylinder L i l).2,he] at hl
    exact hl

end Curvature.ProductSlab.Impulse.ShortData
