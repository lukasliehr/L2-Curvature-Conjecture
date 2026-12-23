import Curvature.Recovery.Budgets.IntrinsicData
import Curvature.Recovery.Budgets.RowSigns

/-!
# Lowered entries of the potential

For Theorem `st:a20-reference-budgets:main`. The potential has its first matrix index raised. A
lowered entry is the entry with the raised index times the row sign `±1`. Multiplication of the
path, of the source, of the versions of the corrected source and of all coefficients by this sign
gives the families of the lowered entry, with the same labels and the same budgets. So the scalar
families may be taken for the lowered entries as well.
-/

open Filter MeasureTheory Module Set Manifold IsManifold TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery.Budgets

open AtomData (EntryIndex place windowOf)
open Connection (lower sign)
open Harmonic (X)
open LapseWords (dW)
open ProductSlab (EntryWave leftOf stripTime)
open ProductSlab.Impulse (shrink)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {κ : PrefixConstants} {S : ℝ}

/-- The row sign of the scalar entry `(d_W B)_l` -/
abbrev rowSign {j : ℕ} (a : EntryIndex j) : ℝ := sign a.2.2.1

/-- The scalar entry of `d^j` of the lowered potential -/
def loweredEntry (D : PrefixDatum.{u} κ S) {j : ℕ} (a : EntryIndex j) :
    D.jet.times × X → ℝ :=
  fun p => jet D.jet.euclidean j (matrices fun i q => lower (D.entries.B i q)) p a

theorem loweredEntry_eq (D : PrefixDatum.{u} κ S) {j : ℕ} (a : EntryIndex j) :
    loweredEntry D a = fun p => rowSign a *
      AtomData.entry D.jet.euclidean D.entries (List.ofFn a.1) a.2 p := by
  funext p
  have h : (fun q => matrices (fun i q => lower (D.entries.B i q)) q a.2) = fun q =>
      rowSign a * matrices D.entries.B q a.2 :=
    funext fun q => (lowered_entries D.entries.B q a.2).1
  refine (jet_apply D.jet.euclidean j p a.1 a.2).trans ?_
  rw [h]
  exact dW_const_mul D.jet.euclidean _ _ (D.entries.smooth a.2.1 a.2.2.1 a.2.2.2) p

theorem rowSign_norm {j : ℕ} (a : EntryIndex j) : ‖((rowSign a : ℝ) : ℂ)‖ = 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  unfold rowSign sign
  split_ifs <;> simp

variable {D : PrefixDatum.{u} κ S}

/-- The families of the lowered entries. Every datum of an entry is multiplied by its row sign. -/
structure LoweredFamilies (R : EntryFamilies D) : Prop where
  /-- the lowered entries -/
  entries : ∀ (j : ℕ) (a : EntryIndex j), loweredEntry D a = fun p => rowSign a *
    AtomData.entry D.jet.euclidean D.entries (List.ofFn a.1) a.2 p
  /-- the paths and the sources -/
  paths : ∀ (j : ℕ) (a : EntryIndex j), ProductSlab.Entry D.wave.toFramed
    (loweredEntry D a ∘ place D.framed D.wave.full) ((rowSign a : ℂ) • R.y j a)
      ((rowSign a : ℂ) • R.F j a)
  /-- the versions of the corrected sources -/
  versions : ∀ (j : ℕ) (K : ClosedCut D.framed.J) (hK : K.left < K.right) (a : EntryIndex j),
    StronglyMeasurable (fun s => (rowSign a : ℂ) • (R.versions j).G K hK a s) ∧
    (fun s => (rowSign a : ℂ) • (R.versions j).G K hK a s) =ᵐ[stripTime K.left K.right]
      D.short.data.corrected (windowOf K hK)
        (leftOf (windowOf K hK) ((rowSign a : ℂ) • R.y j a),
          shrink (windowOf K hK).sub ((rowSign a : ℂ) • R.F j a))
  /-- the conclusions of `st:a25-short-atoms:wave` -/
  waves : ∀ (j : ℕ) (K : ClosedCut D.framed.J) (hK : K.left < K.right) (a : EntryIndex j),
    EntryWave D.short.data (loweredEntry D a ∘ place D.framed D.wave.full)
      ((rowSign a : ℂ) • R.y j a) ((rowSign a : ℂ) • R.F j a) (windowOf K hK)
        fun s => (rowSign a : ℂ) • (R.versions j).G K hK a s
  /-- the initial and the birth coefficients -/
  coefficients : ∀ (j : ℕ) (K : ClosedCut D.framed.J) (hK : K.left < K.right) (a : EntryIndex j),
    D.short.data.signed (windowOf K hK) (leftOf (windowOf K hK) ((rowSign a : ℂ) • R.y j a))
      (fun s => (rowSign a : ℂ) • (R.versions j).G K hK a s) = (rowSign a : ℂ) •
        D.short.data.signed (windowOf K hK) (leftOf (windowOf K hK) (R.y j a))
          ((R.versions j).G K hK a)
  /-- the budgets -/
  budgets : ∀ (j : ℕ) (K : ClosedCut D.framed.J) (hK : K.left < K.right) (a : EntryIndex j),
    D.short.data.signedBudget (windowOf K hK)
      (leftOf (windowOf K hK) ((rowSign a : ℂ) • R.y j a))
        (fun s => (rowSign a : ℂ) • (R.versions j).G K hK a s) =
      D.short.data.signedBudget (windowOf K hK) (leftOf (windowOf K hK) (R.y j a))
        ((R.versions j).G K hK a)

/-- The lowered entries have these families for every choice of paths, sources and versions. -/
theorem EntryFamilies.lowered (R : EntryFamilies D) : LoweredFamilies R := by
  have hp (j : ℕ) (a : EntryIndex j) : ProductSlab.Entry D.wave.toFramed
      (loweredEntry D a ∘ place D.framed D.wave.full) ((rowSign a : ℂ) • R.y j a)
        ((rowSign a : ℂ) • R.F j a) := by
    rw [loweredEntry_eq]
    exact (R.entry j a).scale (rowSign a)
  have hv (j : ℕ) (K : ClosedCut D.framed.J) (hK : K.left < K.right) (a : EntryIndex j) :=
    ProductSlab.version_smul D.short.data (windowOf K hK) (R.y j a) (R.F j a) (rowSign a : ℂ)
      ((R.versions j).agrees K hK a)
  have hm (j : ℕ) (K : ClosedCut D.framed.J) (hK : K.left < K.right) (a : EntryIndex j) :=
    ((R.versions j).strong K hK a).const_smul (rowSign a : ℂ)
  refine ⟨fun j a => loweredEntry_eq D a,hp,fun j K hK a => ⟨hm j K hK a,hv j K hK a⟩,
    fun j K hK a => (hp j a).entryWave (hm j K hK a) (hv j K hK a),fun j K hK a =>
      ProductSlab.signed_smul D.short.data (windowOf K hK) (R.y j a) _ _,fun j K hK a => ?_⟩
  rw [ProductSlab.signedBudget_smul,rowSign_norm,one_mul]

end Curvature.Recovery.Budgets
