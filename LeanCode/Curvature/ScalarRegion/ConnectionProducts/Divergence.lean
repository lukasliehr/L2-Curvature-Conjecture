import Curvature.Connection.Identities
import Curvature.Cartan.Slab

/-!
# Size of the spatial divergence matrix

Lemma 124.8 (`st:fm187-1:connection-products`). The two boost
blocks of the lowered connection contribute the same square sum.
After using the momentum equation, Cauchy–Schwarz pairs one copy
with the rotation block.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.ScalarRegion.ConnectionProducts
open Connection (Setting Mat sign squares)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t) (p : M)

def spatialSquare := ∑ i : Spatial, squares (C.A i.succ p)
def boostSquare := ∑ i : Spatial, ∑ m, C.k i m p ^2
def rotationSquare := ∑ j : Spatial, ∑ i : Spatial, ∑ m, C.r i p m j ^2

theorem spatial_split : spatialSquare C p = 2 * boostSquare C p + rotationSquare C p := by
  have he (i : Spatial) : squares (C.A i.succ p) =
      2 * (∑ m, C.k i m p ^ 2) + ∑ j, ∑ m, C.r i p m j ^ 2 := by
    have hh : C.A i.succ p 0 0 = 0 := (C.skew_entries p _).1
    rw [squares,Fin.sum_univ_succ,Fin.sum_univ_succ,hh]
    have hb (m : Spatial) : C.A i.succ p 0 m.succ = -C.k i m p := (C.spatial_boost i m p).1
    have hc (m : Spatial) : C.A i.succ p m.succ 0 = -C.k i m p := (C.spatial_boost i m p).2.1
    rw [Finset.sum_comm (f := fun j m => C.r i p m j ^ 2)]
    simp only [Fin.sum_univ_succ (n := 3) (f := fun j => C.A _ p _ j ^ 2),hb,hc,
      neg_sq,Finset.sum_add_distrib,zero_pow (by decide : 2 ≠ 0),zero_add, two_mul,
      Setting.r,Connection.rot,Setting.spatialA]
    abel
  simp only [spatialSquare,boostSquare,rotationSquare,he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => ∑ m, C.r i p m j ^ 2)]

theorem S_bound (hc : C.Coulomb) (hm : C.Momentum) :
    √(squares (C.S p)) ≤ spatialSquare C p / 2 := by
  obtain ⟨h₀,h₁,h₂⟩ := C.S_entries hc hm p
  have hh : squares (C.S p) = 2 * ∑ j : Spatial, C.S p 0 j.succ ^ 2 := by
    rw [squares,Fin.sum_univ_succ,Fin.sum_univ_succ,h₀]
    simp only [Fin.sum_univ_succ (n := 3) (f := fun j => C.S p _ j ^ 2),h₂,
      ← fun j => (h₁ j).1,zero_pow (by decide : 2 ≠ 0),zero_add,Finset.sum_const_zero,add_zero,two_mul]
  have hs : ∑ j : Spatial, C.S p 0 j.succ ^ 2 ≤ boostSquare C p * rotationSquare C p := by
    rw [rotationSquare,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [(h₁ j).2,neg_sq]
    simpa only [Fintype.sum_prod_type,boostSquare] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z : Spatial × Spatial => C.k z.1 z.2 p)
        (fun z : Spatial × Spatial => C.r z.1 p z.2 j)
  have hn : 0 ≤ spatialSquare C p := by
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg hn (by norm_num),?_⟩
  rw [hh,spatial_split]
  linarith only [hs,sq_nonneg (2 * boostSquare C p - rotationSquare C p)]

end Curvature.ScalarRegion.ConnectionProducts
