import Curvature.Final.Continuation.GivenDevelopment
import Curvature.Preparation.Common.Result
import Curvature.Showcase.Product.Assembly
import Curvature.Showcase.Result.Sizes
import Curvature.Showcase.Spacetime.Matches

/-!
# The bounds on a given development of the showcase

The statement `GivenDevelopment` follows from the theorem of the library on a prescribed smooth
admissible development. The given development of the showcase matches a smooth development of the
library over the same interval, with the same slice norms and the same volume radius of the slices.
The proof uses neither the bounded curvature theorem nor the assembly that constructs a development
from the data.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u a b

namespace Curvature.Showcase

/-- The bounds on a given development of the showcase, from the existence of the common
preparation. -/
theorem given_development_from (hW : Nonempty Main.Preparation.{u,0,0,u,a,b}) :
    GivenDevelopment.{u} := by
  intro M ν hν
  obtain ⟨T,C,A,hT,hC,-,H⟩ :=
    Final.given_development_from.{u,0,0,u,a,b} hW M.coe_nonneg (NNReal.coe_pos.mpr hν)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨T,C.toNNReal,fun m => (A m.toPNat').toNNReal,hT,Real.toNNReal_pos.mpr hC₀,
    fun D hD h₀ hv T' E t ht => ?_⟩
  have hT' : 0 < T' := E.pos
  have h := D.good
  have hP := D.size_eq h
  obtain ⟨𝒟,R⟩ := exists_matching h hT' E
  obtain ⟨h₁,h₂,h₃⟩ := H (D.toMaximal h) ((D.flat_iff h).mp hD)
    ((hP 0).symm.trans_le (h₀.trans_eq ENNReal.ofReal_coe_nnreal.symm))
    ((ENNReal.ofReal_coe_nnreal.trans_le hv).trans_eq (D.radius_eq h)) 𝒟
  let s : 𝒟.J := ⟨t,R.carrier.ge ⟨ht.1,ht.2.trans (min_le_right _ _)⟩⟩
  have hs : s ∈ {s : 𝒟.J | s.val ∈ Icc 0 T} := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  refine ⟨?_,?_,fun m hm hi => ?_⟩
  · rw [R.curvature_eq hT' 0 s,R.secondForm_eq s]
    exact (le_iSup₂ (f := fun (s : 𝒟.J) (_ : s ∈ {s : 𝒟.J | s.val ∈ Icc 0 T}) =>
      𝒟.N 0 s + 𝒟.derivativeSize s) s hs).trans h₁
  · rw [R.radius_eq s]
    exact (one_div_toNNReal hC₀).trans_le (h₂.trans (iInf₂_le
      (f := fun (s : 𝒟.J) (_ : s ∈ {s : 𝒟.J | s.val ∈ Icc 0 T}) => 𝒟.radius s) s hs))
  · have hm' : ((m.toPNat' : ℕ+) : ℕ) = m := by rw [Nat.toPNat'_coe,if_pos (Nat.lt_of_succ_le hm)]
    obtain ⟨h₄,h₅,-⟩ := h₃ m.toPNat' (by rw [hm',← hP m]; exact hi)
    have H₃ := (le_iSup₂ (f := fun (s : 𝒟.J) (_ : s ∈ {s : 𝒟.J | s.val ∈ Icc 0 T}) =>
      ∑ j ∈ Finset.range ((m.toPNat' : ℕ+) + 1), 𝒟.N j s) s hs).trans (h₄.trans h₅)
    rw [hm',← hP m] at H₃
    exact (Finset.sum_congr rfl fun j _ => R.curvature_eq hT' j s).trans_le H₃

/-- **The bounds on a given maximal development** in the form of the showcase. -/
theorem given_development : GivenDevelopment.{u} :=
  given_development_from.{u,0,0} Preparation.exists_preparation

end Curvature.Showcase
