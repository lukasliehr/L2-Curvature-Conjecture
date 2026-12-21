import Curvature.Bel.BoundedLocalizers
import Curvature.Geometry.CapJets

/-!
# Extension of relative coordinate data near a compact set

Lemma 19.26 (`st:fd021-1:extension`). Local smooth extensions can
be glued on any closed side (in fact on any subset). The cap jet
argument uses uniqueness of ambient derivatives on the half-space.
The target can be any real normed vector space, including dimension zero.
-/

open Filter Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Bel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_extension [FiniteDimensional ℝ E] {H W K : Set E} {G : E → F}
    (ho : IsOpen W) (hK : IsCompact K) (hk : K ⊆ W ∩ H)
    (he : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧
      ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ EqOn g G (U ∩ H)) :
    ∃ (U : Set E) (g : E → F), IsOpen U ∧ K ⊆ U ∧ U ⊆ W ∧ ContDiff ℝ ∞ g ∧
      EqOn g G (U ∩ H) := by
  classical
  choose U hu hp _ g hg hag using fun x : K => he x.val x.property
  have hc : K ⊆ ⋃ i, U i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hp ⟨x,hx⟩⟩
  obtain ⟨n,j,q,_,hq,_,hs,_,A,ha,hka,h1⟩ :=
    bounded_localizers 𝓘(ℝ,E) hK U hu hc
  refine ⟨A ∩ W,fun x => ∑ i, q i x • g (j i) x,ha.inter ho,
    subset_inter hka (hk.trans inter_subset_left),inter_subset_right,?_,?_⟩
  · refine ContDiff.sum fun i _ => contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U (j i)
    · exact (hq i).contDiff.contDiffAt.smul ((hg _).contDiffAt ((hu _).mem_nhds hx))
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@(hs i).2 x) hx)] with y hy
    exact (congrArg (· • g (j i) y) hy).trans (zero_smul _ _)
  · intro x hx
    calc
      _ = ∑ i, q i x • G x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : x ∈ U (j i)
        · rw [hag _ ⟨h,hx.2⟩]
        · rw [image_eq_zero_of_notMem_tsupport (mt (@(hs i).2 x) h),zero_smul,zero_smul]
      _ = G x := by rw [← Finset.sum_smul,h1 _ hx.1.1,one_smul]

theorem extension_jets {t : ℝ} {U W : Set (ℝ × E)} {f g G : ℝ × E → F}
    (hu : IsOpen U) (hw : IsOpen W) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g W)
    (h₁ : EqOn f G (U ∩ {x | x.1 ≤ t})) (h₂ : EqOn g G (W ∩ {x | x.1 ≤ t})) (j : ℕ) :
    EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g)
      ({x | x.1 ≤ t} ∩ (U ∩ W)) := by
  have hd : UniqueDiffOn ℝ {x : ℝ × E | x.1 ≤ t} := by
    have he : {x : ℝ × E | x.1 ≤ t} = Iic t ×ˢ (univ : Set E) := by ext; simp
    rw [he]
    exact (uniqueDiffOn_Iic t).prod isOpen_univ.uniqueDiffOn
  exact ambientJets_eqOn hd hu hw hf hg
    (fun _ hx => (h₁ ⟨hx.2.1,hx.1⟩).trans (h₂ ⟨hx.2.2,hx.1⟩).symm) j

end Curvature.Bel
