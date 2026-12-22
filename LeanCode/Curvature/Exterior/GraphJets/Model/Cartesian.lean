import Curvature.Optical.JetProducts
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Operator jets from Cartesian derivatives at one point

For `st:fd094-1:graph-jets` the domain dimension is four. The spatial
jets of `st:a16-exterior:phase` use the same estimate in dimension
three. Ordered coordinate words are counted before grouping them into
multi-indices, so every multiplicity is retained.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphJets.Model

open Graph.JetBound (finite)
open Optical.JetProducts (jet jet_le)
open Sobolev (Domain MultiIndex axis directional coordinateDirections multiplicity)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m d : ℕ} {u : Domain d → E} {x : Domain d}
    {b : ℝ}

theorem ordered (hu : ContDiffAt ℝ ∞ u x) (j : Fin m → Fin d) :
    iteratedFDeriv ℝ m u x (axis ∘ j) =
      directional (coordinateDirections (multiplicity (List.ofFn j))) u x := by
  obtain ⟨V,hV,h⟩ := hu.contDiffOn (finite m) (by simp)
  obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp hV
  have he := Sobolev.directional_eq_iteratedFDeriv ho (h.mono hs) le_rfl (axis ∘ j) hx
  dsimp only at he
  rw [← he, ← List.map_ofFn]
  exact Sobolev.directional_perm ho (h.mono hs) (by simp)
    (Sobolev.coordinateDirections_perm (List.ofFn j)) hx

theorem of_partials (hd : 1 ≤ d) (hu : ContDiffAt ℝ ∞ u x) (hb : 0 ≤ b)
    (h : ∀ α : MultiIndex d, (∑ i, α i) ≤ m →
      ‖directional (coordinateDirections α) u x‖ ≤ b) :
    jet m u x ≤ (d : ℝ)^m * b := by
  refine jet_le fun k hk => (Sobolev.opNorm_le_sum_coords _).trans ?_
  calc
    _ ≤ ∑ _j : Fin k → Fin d, b := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ordered hu j]
      apply h
      have he := (Sobolev.coordinateDirections_perm (List.ofFn j)).length_eq
      simpa using he.symm.trans_le (by simpa using hk)
    _ = (d : ℝ)^k * b := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hd) hk) hb

theorem post (A : E →L[ℝ] F) (hu : ContDiffAt ℝ ∞ u x) (v : List (Domain d)) :
    directional v (A ∘ u) x = A (directional v u x) := by
  obtain ⟨V,hV,h⟩ := hu.contDiffOn (finite v.length) (by simp)
  obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp hV
  have h₁ := Sobolev.directional_eq_iteratedFDeriv ho
    (A.contDiff.comp_contDiffOn (h.mono hs)) le_rfl v.get hx
  have h₂ := Sobolev.directional_eq_iteratedFDeriv ho (h.mono hs) le_rfl v.get hx
  dsimp only at h₁ h₂
  rw [List.ofFn_get, A.iteratedFDeriv_comp_left hu (finite _)] at h₁
  rw [List.ofFn_get] at h₂
  rw [h₁,h₂]
  rfl

end Curvature.Exterior.GraphJets.Model
