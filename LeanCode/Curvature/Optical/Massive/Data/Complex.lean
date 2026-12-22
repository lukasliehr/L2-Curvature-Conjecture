import Curvature.Optical.Massive.Data.List
import Curvature.Sobolev.Complexification

/-!
# Real list of the complexification

The two real copies of a full tensor array represent its complex
extension isometrically. In these coordinates the doubled projection
acts on the real and imaginary parts separately.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Projection

open Sharp (X)
open Sharp.Frame (Leaf)
open Sobolev (Complexified)
open Sobolev.Complexified (ofPair realPart)

variable {ι : Type*} [Fintype ι] {K : ℝ} {L : Leaf K} (p q : ι → ℕ)

abbrev doubled (p : ι → ℕ) := flatten (fun _ : Fin 2 => p)

def part (i : Fin 2) : Ambient (doubled p) (doubled q) →L[ℝ] Ambient p q :=
  LinearMap.toContinuousLinearMap {
    toFun := row (fun _ : Fin 2 => p) (fun _ => q) i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def pair (u v : Ambient p q) : Ambient (doubled p) (doubled q) :=
  WithLp.toLp 2 fun i => if i.1 = 0 then u i.2 else v i.2

theorem part_pair_zero (u v : Ambient p q) : part p q 0 (pair p q u v) = u := rfl

theorem part_pair_one (u v : Ambient p q) : part p q 1 (pair p q u v) = v := rfl

theorem pair_parts (u : Ambient (doubled p) (doubled q)) :
    pair p q (part p q 0 u) (part p q 1 u) = u := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  fin_cases i <;> rfl

theorem part_norm (u : Ambient (doubled p) (doubled q)) :
    ‖u‖^2 = ‖part p q 0 u‖^2 + ‖part p q 1 u‖^2 := by
  simp only [← real_inner_self_eq_norm_sq]
  rw [row_inner (fun _ : Fin 2 => p) (fun _ => q),Fin.sum_univ_two]
  rfl

def join : Ambient (doubled p) (doubled q) ≃ₗᵢ[ℝ] Complexified (Ambient p q) where
  toFun u := ofPair (part p q 0 u) (part p q 1 u)
  invFun z := pair p q (realPart _ z) (realPart _ (-Complex.I • z))
  left_inv u := by
    obtain ⟨h₀,h₁⟩ := Complexified.ofPair_injective
      (Complexified.ofPair_decomposition (ofPair (part p q 0 u) (part p q 1 u)))
    exact (congrArg₂ (pair p q) h₀ h₁).trans (pair_parts p q u)
  right_inv z := Complexified.ofPair_decomposition z
  map_add' u v := by
    simp only [map_add,Complexified.ofPair,smul_add]
    abel
  map_smul' c u := by
    simp only [map_smul,Complexified.ofPair,RingHom.id_apply,smul_add]
    rw [smul_comm Complex.I c]
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (Complexified.norm_ofPair_sq _ _).trans (part_norm p q u).symm

variable {p q} (R : Projection L p q)

theorem complex_part (x : X) (i : Fin 2) (u : Ambient (doubled p) (doubled q)) :
    part p q i (R.complex.P x u) = R.P x (part p q i u) := rfl

theorem complex_pair (x : X) (u v : Ambient p q) :
    R.complex.P x (pair p q u v) = pair p q (R.P x u) (R.P x v) :=
  (pair_parts p q _).symm

theorem complex_mem (x : X) (u v : Ambient p q) :
    pair p q u v ∈ R.complex.fibre x ↔ u ∈ R.fibre x ∧ v ∈ R.fibre x := by
  rw [mem,R.complex_pair,mem,mem]
  exact ⟨fun h => ⟨congrArg (part p q 0) h,congrArg (part p q 1) h⟩,
    fun h => congrArg₂ (pair p q) h.1 h.2⟩

end Curvature.Optical.Massive.Projection
