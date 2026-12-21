import Curvature.Graph.Coefficients.Sample
import Curvature.Sobolev.Directional

/-!
# Reading ordered partials of a graph coefficient

A time letter can be moved to the innermost derivative at any
point of smoothness. Thus estimates on the full joint derivatives
of the time derivative control every order with a time letter.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph.Coefficients
open Sobolev (directional directional_perm directional_eq_iteratedFDeriv)
open scoped Curvature.Graph.SmoothMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point → F} {z : Point} {l : List Point}

theorem directional_bound (hf : ContDiffAt ℝ ∞ f z) (hl : ∀ a ∈ l, ‖a‖ ≤ 1) :
    ‖directional l f z‖ ≤ ‖iteratedFDeriv ℝ l.length f z‖ := by
  obtain ⟨U,hu,h⟩ := hf.contDiffOn (JetBound.finite l.length) (by simp)
  obtain ⟨O,ho,hop,hz⟩ := mem_nhds_iff.mp hu
  have he := directional_eq_iteratedFDeriv hop (h.mono ho) le_rfl l.get hz
  rw [List.ofFn_get] at he
  rw [he]
  refine ((iteratedFDeriv ℝ l.length f z).le_opNorm _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
    (fun _ _ => norm_nonneg _) (fun i _ => hl _ (List.get_mem l i)))

private theorem last_letter (l : List Point) (v : Point) (f : Point → F) :
    directional (l++[v]) f = directional l (fun z => fderiv ℝ f z v) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,directional,ih]
    rfl

theorem time_letter (hf : ContDiffAt ℝ ∞ f z) (hl : ∀ a ∈ l, ‖a‖ ≤ 1)
    (ht : (1,0) ∈ l) :
    ‖directional l f z‖ ≤
      ‖iteratedFDeriv ℝ (l.length-1) (fun v => fderiv ℝ f v (1,0)) z‖ := by
  classical
  let L := l.erase (1,0)
  have he : l.Perm ((1,0)::L) := List.perm_cons_erase ht
  have hp := he.trans (List.perm_append_comm (l₁ := [(1,0)]) (l₂ := L))
  obtain ⟨U,hu,h⟩ := hf.contDiffOn (JetBound.finite l.length) (by simp)
  obtain ⟨O,ho,hop,hz⟩ := mem_nhds_iff.mp hu
  have H := directional_perm hop (h.mono ho) le_rfl hp hz
  have hn := he.length_eq
  rw [H,last_letter,hn,List.length_cons,Nat.add_sub_cancel]
  exact directional_bound ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) fun a ha =>
    hl a (he.mem_iff.mpr (List.mem_cons_of_mem _ ha))

end Curvature.Graph.Coefficients
