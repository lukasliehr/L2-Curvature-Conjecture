import Curvature.Final.Continuation.GivenDevelopment
import Curvature.Showcase.Result.Sizes

/-!
# The bounds on a given development of the showcase

The statement `GivenDevelopment` follows from the theorem of the library on a prescribed smooth
admissible development. For a real bound `M` of any sign the library is applied with `max M 0`. The
given development of the showcase matches a smooth development of the library over the same
interval, with the same slice norms and the same volume radius of the slices. The proof uses neither
the bounded curvature theorem nor the construction of a development.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u a b

namespace Curvature.Showcase

theorem given_development_of (hQ₂ : Result.DataInputs.{u})
    (hQ₃ : Result.SpacetimeInputs.{u,0,0,u}) (hQ₄ : Result.ExistsMatching.{u})
    (hW : Nonempty Main.Preparation.{u,0,0,u,a,b}) : GivenDevelopment.{u} := by
  intro M ν hν
  obtain ⟨T,C,A,hT,hC,-,H⟩ :=
    Final.given_development_from.{u,0,0,u,a,b} hW (le_max_right M 0) hν
  refine ⟨T,C,fun m => A m.toPNat',hT,zero_lt_one.trans_le hC,
    fun D hD h₀ hv T' hT' E t ht => ?_⟩
  have h := hQ₂.good D
  have hP := hQ₂.size_eq D h
  obtain ⟨𝒟,R⟩ := hQ₄ h hT' E
  obtain ⟨h₁,h₂,h₃⟩ := H (D.toMaximal h) ((hQ₂.flat_iff D h).mp hD)
    ((hP 0).symm.trans_le (h₀.trans (ENNReal.ofReal_le_ofReal (le_max_left M 0))))
    (hv.trans_eq (Result.initial_radius D h)) 𝒟
  let s : 𝒟.J := ⟨t,R.carrier.ge ⟨ht.1,ht.2.trans (min_le_right _ _)⟩⟩
  have hs : s ∈ {s : 𝒟.J | s.val ∈ Icc 0 T} := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  refine ⟨?_,?_,fun m hm hi => ?_⟩
  · rw [Result.curvature_eq hQ₃ R hT' s 0,Result.secondForm_eq hQ₃ R s]
    exact (le_iSup₂ (f := fun (s : 𝒟.J) (_ : s ∈ {s : 𝒟.J | s.val ∈ Icc 0 T}) =>
      𝒟.N 0 s + 𝒟.derivativeSize s) s hs).trans h₁
  · rw [Result.radius_eq R s]
    exact h₂.trans (iInf₂_le (f := fun (s : 𝒟.J) (_ : s ∈ {s : 𝒟.J | s.val ∈ Icc 0 T}) =>
      𝒟.radius s) s hs)
  · have hm' : ((m.toPNat' : ℕ+) : ℕ) = m := by rw [Nat.toPNat'_coe,if_pos (Nat.lt_of_succ_le hm)]
    obtain ⟨h₄,h₅,-⟩ := h₃ m.toPNat' (by rw [hm',← hP m]; exact hi)
    have H₃ := (le_iSup₂ (f := fun (s : 𝒟.J) (_ : s ∈ {s : 𝒟.J | s.val ∈ Icc 0 T}) =>
      ∑ j ∈ Finset.range ((m.toPNat' : ℕ+) + 1), 𝒟.N j s) s hs).trans (h₄.trans h₅)
    rw [hm',← hP m] at H₃
    exact (Finset.sum_congr rfl fun j _ => Result.curvature_eq hQ₃ R hT' s j).trans_le H₃

end Curvature.Showcase
