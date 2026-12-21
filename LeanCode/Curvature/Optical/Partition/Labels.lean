import Curvature.Calculus.Products
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.List.FinRange

/-!
# Derivatives indexed by finite sets

A labelled derivative does not depend on the enumeration of the
labels. Differentiating in one additional direction corresponds
to adjoining a fresh label, even if its direction repeats one of
the earlier vectors.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.Partition
open Sobolev (directional)
variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {x : E}

def D (I : Finset ι) (v : ι → E) (f : E → F) := directional (I.toList.map v) f

@[simp] theorem D_empty (v : ι → E) (f : E → F) : D ∅ v f = f := by
  simp [D,directional]

theorem D_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (I : Finset ι) (v : ι → E) : ContDiffOn ℝ ∞ (D I v f) U := by
  unfold D
  induction I.toList.map v with
  | nil => exact hf
  | cons u l ih =>
    rw [directional]
    exact (ih.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem D_perm (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (I : Finset ι) (v : ι → E) {l : List ι} (hl : l.Nodup)
    (he : ∀ a, a ∈ I ↔ a ∈ l) :
    EqOn (D I v f) (directional (l.map v) f) U := by
  have hp := (List.perm_ext_iff_of_nodup I.nodup_toList hl).mpr
    (fun a => (Finset.mem_toList).trans (he a))
  exact Sobolev.directional_perm ho
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) le_rfl (hp.map v)

theorem D_enum (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U)
    (I : Finset ι) (v : ι → E) {n : ℕ} (e : Fin n → ι)
    (hi : Function.Injective e) (he : ∀ a, a ∈ I ↔ ∃ j, e j = a) :
    D I v f x = iteratedFDeriv ℝ n f x (v ∘ e) := by
  have hh := D_perm ho hf I v (List.nodup_ofFn_ofInjective hi)
    (fun a => (he a).trans List.mem_ofFn.symm) hx
  rw [List.map_ofFn] at hh
  exact hh.trans (Sobolev.directional_eq_iteratedFDeriv ho
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)) le_rfl _ hx)

theorem D_insert [DecidableEq ι] (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hx : x ∈ U) (v : ι → E) {I : Finset ι} {i : ι} (hi : i ∉ I) :
    D (insert i I) v f x = fderiv ℝ (D I v f) x (v i) := by
  have hn : (i :: I.toList).Nodup := List.nodup_cons.mpr ⟨by simpa,I.nodup_toList⟩
  exact D_perm ho hf _ v hn (fun a => by simp) hx

end Curvature.Optical.Partition
