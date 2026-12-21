import Curvature.Einstein.CanonicalWave.Slice
import Curvature.Einstein.Reduced.Jet

/-!
# Gauge cancellation on the initial slice

For `st:einstein-a:canonical`(2a), use the actual first jet within
the patch. Separating the time index from the spatial contraction
identifies the time component with the trace cancellation and the
spatial components with the negative of the prescribed mixed entry.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.CanonicalData.Patch

variable {J : Time.Domain} {U : Set SpatialVector} {x : SpatialVector}
    {h k : Field} {g : X → Sym 4} (p : Patch U h k) (h₀ : (0:ℝ) ∈ J.carrier)
    (hg : ContDiffOn ℝ 1 g (patch J U)) (hd : HasData (patch J U) g (g₀ h) (g₁ h k))

include p h₀ hg hd

theorem gauge_zero (hx : x ∈ U) (ν : Fin 4) :
    gauge (g (point 0 x)) (jetWithin (patch J U) g (point 0 x)) ν = 0 := by
  obtain ⟨_,hi,ht⟩ := p.initial h₀ hd hx
  have hs := p.initial_space h₀ hg hd hx
  simp only [gauge,gaugePolynomial,jetArray,hi,Fin.sum_univ_succ (n := 3),block_zero,prepend_zero,
    block_succ,prepend_succ,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,zero_add]
  cases ν using Fin.cases with
  | zero =>
    simp only [ht,hs,block_zero,block_succ,prepend_zero,prepend_succ,Pi.zero_apply,
      Matrix.smul_apply,smul_eq_mul]
    simp_rw [show ∀ a : ℝ, 0 - (1/2:ℝ) * (-2*a) = a from fun a => by ring]
    unfold trace
    ring
  | succ i =>
    simp only [ht,hs,block_zero,block_succ,prepend_zero,prepend_succ,Pi.zero_apply,
      Matrix.of_apply,mul_zero,sub_zero,neg_one_mul]
    exact neg_add_cancel _

end Curvature.Einstein.CanonicalData.Patch
