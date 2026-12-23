import Curvature.Final.Continuation.MainTheorem
import Curvature.Showcase.Result.Development
import Curvature.Showcase.Result.Sizes
import Curvature.Showcase.Result.Uniqueness

/-!
# The bounded `L²` curvature theorem of the showcase

The statement `BoundedCurvature` follows from the main theorem of the library. For a real bound `M`
of any sign the library is applied with `max M 0`. The datum becomes a labelled maximal datum with
the same sizes and the same volume radius. The development over `[0,T]` of the library gives the
development of the showcase, with the same slice norms. The size of order one is finite on all its
slices. So every other development of the same datum has the same lapse and metrics at the common
times.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u a b

namespace Curvature.Showcase

theorem bounded_curvature_of (hQ₁ : Result.TraceEq.{u}) (hQ₂ : Result.DataInputs.{u})
    (hQ₃ : Result.SpacetimeInputs.{u,0,0,u}) (hQ₄ : Result.ExistsMatching.{u})
    (hW : Nonempty Main.Preparation.{u,0,0,u,a,b}) : BoundedCurvature.{u} := by
  intro M ν hν
  obtain ⟨T,C,A,hT,hC,-,H⟩ :=
    Final.main_theorem_from.{u,u,a,b,0,0,0} hW (le_max_right M 0) hν
  refine ⟨T,C,fun m => A m.toPNat',hT,hC,fun D hD hs h₀ hv => ?_⟩
  have h := hQ₂.good D
  have hP := hQ₂.size_eq D h
  have hs' (m : ℕ) : (D.toMaximal h).P m < ⊤ := (hP m).symm.trans_lt (hs m)
  obtain ⟨𝒟,hG,-,h₁,h₂,h₃,-⟩ := H (D.toMaximal h) ((hQ₂.flat_iff D h).mp hD)
    ((hP 0).symm.trans_le (h₀.trans (ENNReal.ofReal_le_ofReal (le_max_left M 0))))
    (hv.trans_eq (Result.initial_radius D h)) hs'
  obtain ⟨E,R⟩ := exists_development_of hQ₁ hQ₃ hT 𝒟 hG.interval
  refine ⟨E,fun t ht => ?_,fun m hm t ht => ?_,fun T' hT' E' t ht => ?_⟩
  · let s : 𝒟.J := ⟨t,hG.interval.ge ht⟩
    rw [Result.curvature_eq hQ₃ R hT s 0,Result.secondForm_eq hQ₃ R s,Result.radius_eq R s]
    exact ⟨(le_iSup (fun s => 𝒟.N 0 s + 𝒟.derivativeSize s) s).trans h₁,
      h₂.trans (iInf_le (fun s => 𝒟.radius s) s)⟩
  · let s : 𝒟.J := ⟨t,hG.interval.ge ht⟩
    have hm' : ((m.toPNat' : ℕ+) : ℕ) = m := by rw [Nat.toPNat'_coe,if_pos (Nat.lt_of_succ_le hm)]
    have H₃ := (le_iSup (fun s => ∑ j ∈ Finset.range ((m.toPNat' : ℕ+) + 1), 𝒟.N j s) s).trans
      (h₃ m.toPNat')
    rw [hm',← hP m] at H₃
    exact (Finset.sum_congr rfl fun j _ => Result.curvature_eq hQ₃ R hT s j).trans_le H₃
  · obtain ⟨𝒟',R'⟩ := hQ₄ h hT' E'
    have hf : 𝒟.dev.CommonFiniteness 𝒟'.dev := fun r hr _ => .inl (.inr
      (((le_iSup (fun s => ∑ j ∈ Finset.range ((1 : ℕ+) + 1), 𝒟.N j s) ⟨r,hr.1⟩).trans
        (h₃ 1)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hs' 1))))
    obtain ⟨hn,hg,-⟩ := Result.fields_unique 𝒟 𝒟' R R' hf ht
    exact ⟨hn,hg⟩

end Curvature.Showcase
