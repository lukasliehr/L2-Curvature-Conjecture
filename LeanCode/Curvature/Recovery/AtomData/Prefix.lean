import Curvature.Recovery.AtomData.Atoms
import Curvature.Recovery.Budgets.Prefix

/-!
# Word atoms of a reference datum

Lemma `st:fd179-1:atoms` for a datum of Definition `st:fd179-1:prefix`. The framed product, the
potential, the phases with all labels and the short data are the ones of the datum, and the size is
`η = Mε`. The wave product of the datum is its framed product with the same phases.
-/

open Filter MeasureTheory Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery.AtomData

open Budgets (PrefixConstants PrefixDatum)
open LowReference (hessianSize whole)
open ProductSlab (HomForcing chartWeight)
open Restart.Completed (Graph)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

/-- The paths and sources of the entries of order `j` of a reference datum -/
theorem prefix_paths {κ : PrefixConstants} {S : ℝ} (D : PrefixDatum.{u} κ S) {j : ℕ}
    {y : EntryIndex j → C(Icc 0 S, Graph (chartWeight D.short.θ))}
    {F : EntryIndex j → HomForcing 0 S}
    (T : ∀ a : EntryIndex j, ProductSlab.Entry D.wave.toFramed
      (entry D.jet.euclidean D.entries (List.ofFn a.1) a.2 ∘ place D.framed D.wave.full)
        (y a) (F a)) :
    AtomPaths D.framed D.entries D.faces D.wave D.short.θ y F :=
  ⟨D.same,D.same_phases,T⟩

/-- **Lemma** `st:fd179-1:atoms`. For the fixed parameters `κ` of `st:fd179-1:prefix`, the order
`j`, `C_l ≥ 1` and the bounds `L, C_S, C_H ≥ 1` of the cap data there is a constant `c` such that
all conclusions hold for every datum with the assumed bounds at the size `η = Mε`, for every choice
of strongly measurable versions of the corrected sources. -/
theorem prefix_atoms (κ : PrefixConstants) (j : ℕ) {Cl L CS CH : ℝ} (hl : 1 ≤ Cl) (hL : 1 ≤ L)
    (hS : 1 ≤ CS) (hH : 1 ≤ CH) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {S : ℝ} (D : PrefixDatum.{u} κ S)
      {y : EntryIndex j → C(Icc 0 S, Graph (chartWeight D.short.θ))}
      {F : EntryIndex j → HomForcing 0 S}
      (T : ∀ a : EntryIndex j, ProductSlab.Entry D.wave.toFramed
        (entry D.jet.euclidean D.entries (List.ofFn a.1) a.2 ∘ place D.framed D.wave.full)
          (y a) (F a))
      (V : Versions D.framed D.short.data y F),
      CapSetting D.framed D.entries (κ.M * D.ε) L CS CH →
      (∀ s : D.framed.J, D.framed.slab.geometricSize (κ.M * D.ε) 0 s ≤
        ENNReal.ofReal (Cl * (κ.M * D.ε))) →
      (∀ (s : D.framed.J) (l : Fin 3 × Fin 4 × Fin 4),
        hessianSize D.framed (fun p => matrices D.entries.B p l) s +
          D.framed.slab.leaves.slice 2 (grad D.jet.euclidean (time D.jet.euclidean
            (single fun p => matrices D.entries.B p l))) s +
          D.framed.slab.leaves.slice 2 (grad D.jet.euclidean
            (single fun p => matrices D.entries.B p l)) s ≤ ENNReal.ofReal (Cl * (κ.M * D.ε))) →
      D.framed.slab.sizeJ (whole D.framed) D.entries 0 ≤
        ENNReal.ofReal (Cl * (κ.M * D.ε) ^ 2) →
      AtomConclusions (prefix_paths D T) V (κ.M * D.ε) c := by
  obtain ⟨c,hc,h⟩ := atoms.{0,0,0,u} j hl κ.one_le_Cwave hL hS hH
  exact ⟨c,hc,fun D _ _ T V h₁ h₂ h₃ h₄ => h (prefix_paths D T) V h₁ D.short.wave_le h₂ h₃ h₄⟩

end Curvature.Recovery.AtomData
