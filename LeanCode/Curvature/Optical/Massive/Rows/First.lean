import Curvature.Optical.Massive.Rows.Structure

/-!
# Clifford identities for the scalar-pair block

For `st:fd110-1:rows`, expand the four entries in the positive
orthonormal frame. In particular the curl row and the rotated
gradient row have opposite transposes.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sobolev (Gradient)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 500000

theorem W₁_ext {u v : W₁} (ha : u.ofLp.1 0 = v.ofLp.1 0) (hb : u.ofLp.1 1 = v.ofLp.1 1)
    (hc : u.ofLp.2 0 = v.ofLp.2 0) (hd : u.ofLp.2 1 = v.ofLp.2 1) : u = v := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply PiLp.ext
    intro i
    fin_cases i
    · exact ha
    · exact hb
  · apply PiLp.ext
    intro i
    fin_cases i
    · exact hc
    · exact hd

theorem A₁_apply (g : Gradient 2 W₁) :
    block₁.A g = WithLp.toLp 2 (divCurl g,divCurlStar g) := rfl

theorem S₁_apply (u : W₁) :
    block₁.S u = WithLp.toLp 2 (0,WithLp.toLp 2 ![-u.ofLp.2 1,u.ofLp.2 0]) :=
  W₁_ext rfl rfl (turnCovector_entries u.ofLp.2).1 (turnCovector_entries u.ofLp.2).2

theorem parallel₁ (g : Gradient 2 W₁) : block₁.S (block₁.A g) = block₁.A (block₁.extra.S g) := by
  apply W₁_ext <;>
    simp [A₁_apply,divCurl_apply,divCurlStar_apply,Block.extra_S_zero,Block.extra_S_one,S₁_apply] <;>
    abel

theorem skew₁ (ξ : X) (u v : W₁) :
    ⟪block₁.symbol ξ u,v⟫_ℂ = -⟪u,block₁.symbol ξ v⟫_ℂ := by
  rw [pair₁,pair₁]
  simp [Block.symbol_apply,A₁_apply,divCurl_apply,divCurlStar_apply,Block.insert_apply,
    Fin.sum_univ_two,Complex.real_smul]
  ring

theorem square₁ (ξ : X) (u : W₁) :
    block₁.symbol ξ (block₁.symbol ξ u) = -(‖ξ‖^2) • u := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  apply W₁_ext <;>
    simp [Block.symbol_apply,A₁_apply,divCurl_apply,divCurlStar_apply,Block.insert_apply,
      Complex.real_smul] <;> ring

theorem clifford₁ : block₁.Clifford := ⟨metric₁,parallel₁,skew₁,square₁⟩

end Curvature.Optical.Massive
