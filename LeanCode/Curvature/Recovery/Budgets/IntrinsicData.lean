import Curvature.Recovery.AtomData.Prefix
import Curvature.Recovery.Budgets.ConstantChoice
import Curvature.Recovery.Budgets.Domains
import Curvature.Recovery.Budgets.LeafFields

/-!
# The interval datum of a reference datum

For Theorem `st:a20-reference-budgets:main`. A datum of `st:fd179-1:prefix` with the leaf estimates
of `st:fd179-1:leaf` has the low estimates of `st:fd179-1:low` at the size `η = Mε`. For every order
`j` the entries of `d^j B` have paths and sources by `st:fd179-1:domains`, and on every closed cut
of positive length the corrected sources have strongly measurable versions. For every such choice
the short waves of `st:fd179-1:atoms` on all cuts and at all orders give one datum of
`st:fd179-1:interval`, with bounds which depend only on the fixed parameters.
-/

open Filter MeasureTheory Module Set Manifold IsManifold TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery.Budgets

open AtomData (AtomConclusions EntryIndex Versions place prefix_atoms prefix_paths tuple)
open LowReference (LeafEstimates LowEstimates hessianSize whole)
open ProductSlab (HomForcing chartWeight)
open Restart.Completed (Graph)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {κ : PrefixConstants} {S : ℝ}

/-- The low estimates of a datum with the constant `C_l = max(C_g,C_s)` -/
theorem PrefixDatum.low_estimates (D : PrefixDatum.{u} κ S) {Cs : ℝ}
    (h : ∀ s : D.framed.J, LeafEstimates (D.jet.euclidean.spatial (D.framed.slab.level s))
      (spatialFrame D.jet.euclidean (D.framed.slab.level s)) Cs) :
    LowEstimates D.framed D.entries D.faces (max κ.Cg Cs) (κ.M * D.ε) := by
  have hη : 0 < κ.M * D.ε := mul_pos (zero_lt_one.trans_le κ.one_le_M) D.pos
  exact ⟨hη,D.size_le,κ.one_le_Cg.trans (le_max_left _ _),D.entries_normalized,D.faces_labels,
    D.product.mono (le_max_left _ _) hη.le,D.estimates.mono (le_max_left _ _) hη.le,
    fun s => leafEstimates_mono (le_max_right _ _) (h s)⟩

/-! ### Paths, sources and versions -/

/-- The scalar entries `φ` of `d^j B` for all orders `j ≥ 0`, with the paths `(φ,Tφ)` in the
coordinate graph of the short datum, the sources `□φ` in `L²([0,S],dt;Ḣ¹)` and one strongly
measurable version of the corrected source on every closed cut of positive length. -/
structure EntryFamilies (D : PrefixDatum.{u} κ S) where
  y : ∀ j : ℕ, EntryIndex j → C(Icc 0 S, Graph (chartWeight D.short.θ))
  F : ∀ j : ℕ, EntryIndex j → HomForcing 0 S
  entry : ∀ (j : ℕ) (a : EntryIndex j), ProductSlab.Entry D.wave.toFramed
    (AtomData.entry D.jet.euclidean D.entries (List.ofFn a.1) a.2 ∘
      place D.framed D.wave.full) (y j a) (F j a)
  versions : ∀ j : ℕ, Versions D.framed D.short.data (y j) (F j)

/-- By `st:fd179-1:domains` there are paths and sources, and there are versions. -/
theorem EntryFamilies.nonempty (D : PrefixDatum.{u} κ S) : Nonempty (EntryFamilies D) := by
  have h (j : ℕ) (a : EntryIndex j) :=
    D.toReferenceProduct.entry_path (chartWeight D.short.θ) (List.ofFn a.1) a.2
  choose y F hy using h
  exact ⟨⟨y,F,hy,fun j => (Versions.nonempty D.framed D.short.data (y j) (F j)).some⟩⟩

variable {D : PrefixDatum.{u} κ S}

/-- The signed data of all entries on all cuts, given by the short waves -/
def EntryFamilies.data (R : EntryFamilies D) : CutData D.framed D.entries D.faces :=
  fun K hK j => tuple (prefix_paths D (R.entry j)) (R.versions j) K hK

/-- The conclusions of `st:fd179-1:atoms` at every order, with constants fixed before the datum -/
abbrev EntryFamilies.Atoms (R : EntryFamilies D) (c : ℕ → ℝ) : Prop :=
  ∀ j, AtomConclusions (prefix_paths D (R.entry j)) (R.versions j) (κ.M * D.ε) (c j)

/-- The bounds of `st:fd179-1:atoms` at all orders for the constant `C_l`. The constants depend only
on the fixed parameters, on `C_l` and on the order. -/
theorem exists_atoms (κ : PrefixConstants) {Cl : ℝ} (hl : 1 ≤ Cl) : ∃ c : ℕ → ℝ,
    (∀ j, 1 ≤ c j) ∧ ∀ {S : ℝ} {D : PrefixDatum.{u} κ S} (R : EntryFamilies D),
      LowEstimates D.framed D.entries D.faces Cl (κ.M * D.ε) → R.Atoms c := by
  choose c hc ha using fun j =>
    prefix_atoms.{u} κ j hl (by linarith : (1:ℝ) ≤ 8 * Cl) hl hl
  refine ⟨c,hc,fun {S D} R h j => ha j D (R.entry j) (R.versions j)
    (D.toReferenceProduct.cap_setting h) (fun s => le_trans ?_ (h.product.leaf s))
    (fun s l => (le_iSup (fun s : D.framed.J =>
      hessianSize D.framed (fun p => matrices D.entries.B p l) s +
        D.framed.slab.leaves.slice 2 (grad D.jet.euclidean (time D.jet.euclidean
          (single fun p => matrices D.entries.B p l))) s +
        D.framed.slab.leaves.slice 2 (grad D.jet.euclidean
          (single fun p => matrices D.entries.B p l)) s) s).trans (h.wave.entry l))
    (le_trans (le_add_self.trans le_self_add) h.wave.wave)⟩
  iterate 10 refine le_trans ?_ le_self_add
  exact le_self_add

/-! ### The interval datum -/

/-- The numerical bounds of the interval datum -/
def intervalConstants {Cl : ℝ} {c : ℕ → ℝ} (hl : 1 ≤ Cl) (hc : ∀ j, 1 ≤ c j) :
    IntervalConstants where
  low := Cl
  cap := 8 * Cl
  embedding := Cl
  hessian := Cl
  base := c 0
  wave := c
  one_le_low := hl
  one_le_cap := by linarith
  one_le_embedding := hl
  one_le_hessian := hl
  one_le_base := hc 0
  one_le_wave j _ := hc j

variable {Cl : ℝ} {c : ℕ → ℝ}

/-- The fields of `st:fd179-1:interval` hold with these bounds. -/
theorem EntryFamilies.interval (R : EntryFamilies D) (hl : 1 ≤ Cl) (hc : ∀ j, 1 ≤ c j)
    (h : LowEstimates D.framed D.entries D.faces Cl (κ.M * D.ε)) (ha : R.Atoms c) :
    RecoveryInterval D.framed R.data (κ.M * D.ε) (sourceCost D.framed D.entries)
      (intervalConstants hl hc) where
  low := h
  cap := D.toReferenceProduct.cap_setting h
  phases := D.fixed
  fields j _ := D.toReferenceProduct.sizeN_lt_top j
  sizes j _ s := D.toReferenceProduct.geometricSize_lt_top h j s
  vector_six s := (D.toReferenceProduct.vector_mem s).1
  vector_two s := (D.toReferenceProduct.vector_mem s).2
  base K hK := le_trans (add_le_add_left le_self_add _) ((ha 0).base rfl K hK)
  wave j hj K hK := (ha j).positive hj K hK
  additive j _ := (ha j).additive
  majorant j _ K _ := (ha j).majorant K

/-- The interval datum with all its fields -/
def EntryFamilies.model (R : EntryFamilies D) (hl : 1 ≤ Cl) (hc : ∀ j, 1 ≤ c j)
    (h : LowEstimates D.framed D.entries D.faces Cl (κ.M * D.ε)) (ha : R.Atoms c) :
    IntervalModel.{0,0,0} (intervalConstants hl hc) where
  C := D.jet.euclidean
  S := S
  P := D.framed
  B := D.entries
  Φ := D.faces
  W := R.data
  η := κ.M * D.ε
  A := sourceCost D.framed D.entries
  datum := R.interval hl hc h ha

end Curvature.Recovery.Budgets
