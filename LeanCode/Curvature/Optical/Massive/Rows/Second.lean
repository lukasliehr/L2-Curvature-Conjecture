import Curvature.Optical.Massive.Rows.Structure

/-!
# Clifford identities for the trace-free block

For `st:fd110-1:rows`, use the two independent entries of a symmetric
trace-free matrix to calculate the symbols. Their contribution to the
inner product has multiplicity two, including the off-diagonal entry.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sobolev (Gradient)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 650000

theorem W₂_ext {u v : W₂} (ha : u.ofLp.1.val ![0,0] = v.ofLp.1.val ![0,0])
    (hb : u.ofLp.1.val ![0,1] = v.ofLp.1.val ![0,1]) (hc : u.ofLp.2 0 = v.ofLp.2 0)
    (hd : u.ofLp.2 1 = v.ofLp.2 1) : u = v := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply (stfCoordinates ℂ).injective
    funext i
    fin_cases i
    · exact ha
    · exact hb
  · apply PiLp.ext
    intro i
    fin_cases i
    · exact hc
    · exact hd

private theorem symm (u : stf ℂ) : u.val ![1,0] = u.val ![0,1] := u.property.1 1 0

private theorem trace (u : stf ℂ) : u.val ![1,1] = -u.val ![0,0] := by
  have he := u.property.2
  rw [Fin.sum_univ_two] at he
  exact eq_neg_of_add_eq_zero_right he

theorem pair₂_entries (u v : W₂) :
    ⟪v,u⟫_ℂ = 2 * (u.ofLp.1.val ![0,0] * conj (v.ofLp.1.val ![0,0]) +
      u.ofLp.1.val ![0,1] * conj (v.ofLp.1.val ![0,1])) +
      u.ofLp.2 0 * conj (v.ofLp.2 0) + u.ofLp.2 1 * conj (v.ofLp.2 1) := by
  rw [pair₂]
  simp only [Fin.sum_univ_two,symm,trace,map_neg]
  ring

theorem A₂_diag (g : Gradient 2 W₂) :
    (block₂.A g).ofLp.1.val ![0,0] = -(√2 : ℝ) *
      (((g 0).ofLp.2 0 - (g 1).ofLp.2 1) / 2) := by
  change (√2 : ℝ) • (div₂Star g).val ![0,0] = _
  rw [div₂Star_apply,Complex.real_smul]
  simp only [if_true,Fin.sum_univ_two]
  ring

theorem A₂_off (g : Gradient 2 W₂) :
    (block₂.A g).ofLp.1.val ![0,1] = -(√2 : ℝ) *
      (((g 0).ofLp.2 1 + (g 1).ofLp.2 0) / 2) := by
  change (√2 : ℝ) • (div₂Star g).val ![0,1] = _
  simp [div₂Star_apply,Complex.real_smul]

theorem A₂_first (g : Gradient 2 W₂) :
    (block₂.A g).ofLp.2 0 = (√2 : ℝ) *
      ((g 0).ofLp.1.val ![0,0] + (g 1).ofLp.1.val ![0,1]) := by
  change (√2 : ℝ) • div₂ g 0 = _
  rw [Complex.real_smul,div₂_apply,Fin.sum_univ_two,symm]

theorem A₂_second (g : Gradient 2 W₂) :
    (block₂.A g).ofLp.2 1 = (√2 : ℝ) *
      ((g 0).ofLp.1.val ![0,1] - (g 1).ofLp.1.val ![0,0]) := by
  change (√2 : ℝ) • div₂ g 1 = _
  rw [Complex.real_smul,div₂_apply,Fin.sum_univ_two,trace,sub_eq_add_neg]

theorem S₂_diag (u : W₂) : (block₂.S u).ofLp.1.val ![0,0] = -2 * u.ofLp.1.val ![0,1] := by
  change (turnTensor u.ofLp.1).val ![0,0] = _
  rw [turnTensor_apply,PiLp.neg_apply,action_two]
  simp [Fin.sum_univ_two,turn,symm]
  ring

theorem S₂_off (u : W₂) : (block₂.S u).ofLp.1.val ![0,1] = 2 * u.ofLp.1.val ![0,0] := by
  change (turnTensor u.ofLp.1).val ![0,1] = _
  rw [turnTensor_apply,PiLp.neg_apply,action_two]
  simp [Fin.sum_univ_two,turn,trace]
  ring

theorem S₂_first (u : W₂) : (block₂.S u).ofLp.2 0 = -u.ofLp.2 1 :=
  (turnCovector_entries u.ofLp.2).1

theorem S₂_second (u : W₂) : (block₂.S u).ofLp.2 1 = u.ofLp.2 0 :=
  (turnCovector_entries u.ofLp.2).2

theorem parallel₂ (g : Gradient 2 W₂) : block₂.S (block₂.A g) = block₂.A (block₂.extra.S g) := by
  apply W₂_ext <;>
    simp only [A₂_diag,A₂_off,A₂_first,A₂_second,S₂_diag,S₂_off,S₂_first,S₂_second,
      Block.extra_S_zero,Block.extra_S_one,WithLp.ofLp_add,WithLp.ofLp_sub,Prod.fst_add,
      Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Submodule.coe_add,Submodule.coe_sub,
      PiLp.add_apply,PiLp.sub_apply] <;> ring

theorem skew₂ (ξ : X) (u v : W₂) :
    ⟪block₂.symbol ξ u,v⟫_ℂ = -⟪u,block₂.symbol ξ v⟫_ℂ := by
  rw [pair₂_entries,pair₂_entries]
  simp only [Block.symbol_apply,A₂_diag,A₂_off,A₂_first,A₂_second,Block.insert_apply,
    WithLp.ofLp_smul,Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,PiLp.smul_apply]
  simp [Complex.real_smul,map_ofNat]
  ring

theorem square₂ (ξ : X) (u : W₂) :
    block₂.symbol ξ (block₂.symbol ξ u) = -(‖ξ‖^2) • u := by
  have hs : ((√2 : ℝ) : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  apply W₂_ext <;>
    simp only [Block.symbol_apply,A₂_diag,A₂_off,A₂_first,A₂_second,Block.insert_apply,
      WithLp.ofLp_smul,Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,PiLp.smul_apply] <;>
      simp [Complex.real_smul] <;> ring_nf <;> rw [hs] <;> ring

theorem clifford₂ : block₂.Clifford := ⟨metric₂,parallel₂,skew₂,square₂⟩

end Curvature.Optical.Massive
