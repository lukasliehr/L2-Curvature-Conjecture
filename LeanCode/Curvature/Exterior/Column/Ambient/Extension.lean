import Curvature.Exterior.Column.Ambient.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A global positive extension for the time-cut construction

In `st:fd094-1:comparison` the local germs need not have a
uniform time width on the noncompact label space. Smooth convex
selection preserves the exact lapse and metric on the closed slab
and their positivity everywhere. No equation off the slab is used.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X Sym)
open Einstein.BottomConstraints (NormalExtension Data domain)

private def cone : Set (ℝ × Sym 3) := {w | 0 < w.1 ∧ w.2.val.PosDef}

private theorem convex_cone : Convex ℝ cone := by
  intro u hu v hv a b ha hb he
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_add] at he
    rw [← h,he,zero_smul,one_smul,zero_add]
    exact hv
  change 0 < a * u.1 + b * v.1 ∧ (a • u.2.val + b • v.2.val).PosDef
  exact ⟨add_pos_of_pos_of_nonneg (mul_pos h hu.1) (mul_nonneg hb hv.1.le),
    (hu.2.smul h).add_posSemidef (hv.2.posSemidef.smul hb)⟩

theorem extension {S : ℝ} {n : X → ℝ} {g : X → Sym 3} (d : Data S univ n g) :
    ∃ A : NormalExtension S univ n g, A.V = univ := by
  classical
  let D := domain S univ
  have hc : IsClosed D := by
    have he : D = clock ⁻¹' Icc 0 S := by ext; simp [D,domain,clock]
    rw [he]
    exact isClosed_Icc.preimage clock_smooth.continuous
  let V (z : X) := if z ∈ D then {(n z,g z)} else cone
  have hv : ∀ z, Convex ℝ (V z) := by
    intro z
    unfold V
    split
    · exact convex_singleton _
    · exact convex_cone
  have hl (z : X) : ∃ U ∈ 𝓝 z, ∃ G : X → ℝ × Sym 3,
      ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,ℝ × Sym 3) ∞ G U ∧ ∀ y ∈ U, G y ∈ V y := by
    by_cases hz : z ∈ D
    · obtain ⟨A,ha⟩ := d.extension hz
      refine ⟨A.V,A.openSet.mem_nhds ha,fun y => (A.N y,A.G y),
        contMDiffOn_iff_contDiffOn.mpr (A.lapse.prodMk A.spatial),fun y hy => ?_⟩
      unfold V
      split
      · rename_i h
        exact mem_singleton_iff.mpr (Prod.ext (A.lapse_eq ⟨h,hy⟩) (A.spatial_eq ⟨h,hy⟩))
      · exact ⟨A.positive _ hy,A.definite _ hy⟩
    · refine ⟨Dᶜ,hc.isOpen_compl.mem_nhds hz,
        fun _ => (1,Einstein.symmetric 1 Matrix.isSymm_one),contMDiffOn_const,fun y hy => ?_⟩
      rw [show V y = cone from if_neg hy]
      exact ⟨zero_lt_one,Matrix.PosDef.one⟩
  obtain ⟨G,hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,X) (n := ⊤) hv hl
  have hs : ContDiff ℝ ∞ G := contMDiff_iff_contDiff.mp G.contMDiff
  have he (z) (hz : z ∈ D) : G z = (n z,g z) := by
    simpa only [V,if_pos hz,mem_singleton_iff] using hG z
  have hp (z) : G z ∈ cone := by
    by_cases hz : z ∈ D
    · rw [he z hz]
      exact ⟨d.positive z hz,d.definite z hz⟩
    simpa only [V,if_neg hz] using hG z
  exact ⟨⟨univ,isOpen_univ,fun z => (G z).1,fun z => (G z).2,hs.fst.contDiffOn,hs.snd.contDiffOn,
    fun z _ => (hp z).1,fun z _ => (hp z).2,fun z hz => congrArg Prod.fst (he z hz.1),
    fun z hz => congrArg Prod.snd (he z hz.1)⟩,rfl⟩

end Curvature.Exterior.Column
