import Curvature.Final.Continuation.MainTheorem
import Curvature.Preparation.Common.Result
import Curvature.Showcase.Product.Assembly
import Curvature.Showcase.Result.Development
import Curvature.Showcase.Result.Sizes
import Curvature.Showcase.Result.Uniqueness
import Curvature.Showcase.Spacetime.Matches

/-!
# The bounded `L²` curvature theorem of the showcase

The statement `BoundedCurvature` follows from the main theorem of the library. The datum becomes a
labelled maximal datum with the same sizes and the same volume radius. The development over `[0,T]`
of the library gives the development of the showcase, with the same slice norms. Its end atlas over
the whole interval gives one continuous family of ends. The size of order one is finite on all its
slices. So every other development of the same datum has the same lapse and metrics at the common
times.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal NNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u a b

namespace Curvature.Showcase

/-- The bounded curvature theorem of the showcase, from the existence of the common preparation. -/
theorem bounded_curvature_from (hW : Nonempty Main.Preparation.{u,0,0,u,a,b}) :
    BoundedCurvature.{u} := by
  intro M ν hν
  obtain ⟨T,C,A,hT,hC,-,H⟩ :=
    Final.main_theorem_from.{u,u,a,b,0,0,0} hW M.coe_nonneg (NNReal.coe_pos.mpr hν)
  refine ⟨T,C.toNNReal,fun m => (A m.toPNat').toNNReal,hT,Real.toNNReal_pos.mpr hC,
    fun D hD hs h₀ hv => ?_⟩
  have h := D.good
  have hP := D.size_eq h
  have hs' (m : ℕ) : (D.toMaximal h).P m < ⊤ := (hP m).symm.trans_lt (hs m)
  obtain ⟨𝒟,hG,⟨𝒜,-,h𝒜⟩,h₁,h₂,h₃,-⟩ := H (D.toMaximal h) ((D.flat_iff h).mp hD)
    ((hP 0).symm.trans_le (h₀.trans_eq ENNReal.ofReal_coe_nnreal.symm))
    ((ENNReal.ofReal_coe_nnreal.trans_le hv).trans_eq (D.radius_eq h)) hs'
  obtain ⟨E,R⟩ := exists_development hT 𝒟 hG.interval
  refine ⟨E,fun t ht => ?_,fun m hm t ht => ?_,Represents.flatFamily_of_endAtlas R h𝒜,
    fun T' E' t ht => ?_⟩
  · let s : 𝒟.J := ⟨t,hG.interval.ge ht⟩
    rw [R.curvature_eq hT 0 s,R.secondForm_eq s,R.radius_eq s]
    exact ⟨(le_iSup (fun s => 𝒟.N 0 s + 𝒟.derivativeSize s) s).trans h₁,
      (one_div_toNNReal hC).trans_le (h₂.trans (iInf_le (fun s => 𝒟.radius s) s))⟩
  · let s : 𝒟.J := ⟨t,hG.interval.ge ht⟩
    have hm' : ((m.toPNat' : ℕ+) : ℕ) = m := by rw [Nat.toPNat'_coe,if_pos (Nat.lt_of_succ_le hm)]
    have H₃ := (le_iSup (fun s => ∑ j ∈ Finset.range ((m.toPNat' : ℕ+) + 1), 𝒟.N j s) s).trans
      (h₃ m.toPNat')
    rw [hm',← hP m] at H₃
    exact (Finset.sum_congr rfl fun j _ => R.curvature_eq hT j s).trans_le H₃
  · obtain ⟨𝒟',R'⟩ := exists_matching h E'.pos E'
    have hf : 𝒟.dev.CommonFiniteness 𝒟'.dev := fun r hr _ => .inl (.inr
      (((le_iSup (fun s => ∑ j ∈ Finset.range ((1 : ℕ+) + 1), 𝒟.N j s) ⟨r,hr.1⟩).trans
        (h₃ 1)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hs' 1))))
    obtain ⟨hn,hg,-⟩ := Result.fields_unique 𝒟 𝒟' R R' hf ht
    exact ⟨hn,hg⟩

/-- **The bounded `L²` curvature theorem** in the form of the showcase. -/
theorem bounded_curvature : BoundedCurvature.{u} :=
  bounded_curvature_from.{u,0,0} Preparation.exists_preparation

end Curvature.Showcase
