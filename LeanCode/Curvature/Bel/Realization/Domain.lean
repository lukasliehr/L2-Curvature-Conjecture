import Curvature.Bel.OpenData.Actions
import Curvature.Bel.Restrictions.Sums

/-!
# An open domain for all comparison functions

Lemma 19.42 (`st:fd021-1:realization`). At a spatial origin we only keep
points strictly inside the side inequality. All the extensions agree
on the entire part of this neighbourhood in the original chart.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Restrictions

variable {R : Region} (c : Restrictions R) {p : ChartPoint}

def U : Set ChartPoint := (R.W ∩ Prod.snd ⁻¹' R.projection) ∩
  ({p : ChartPoint | p.2 ≠ 0} ∪ {p | 0 < R.sideFunction p}) ∩
  ⋂ o : c.Opt, o.val.1.domain

theorem openU : IsOpen c.U := by
  have hc : Continuous R.sideFunction :=
    (continuous_const.sub continuous_snd.norm).sub (continuous_const.mul continuous_fst)
  exact ((R.openW.inter ((R.toShape.projection_open R.openW).preimage continuous_snd)).inter
    ((isClosed_singleton.isOpen_compl.preimage continuous_snd).union
      (isOpen_lt continuous_const hc))).inter
        (isOpen_iInter_of_finite fun o => o.val.1.domain_open)

theorem omega_sub : R.omega ⊆ c.U := by
  intro p hp
  refine ⟨⟨⟨hp.1.1,⟨p,hp.1,rfl⟩⟩,?_⟩,mem_iInter.mpr fun o => o.val.1.subset hp.1⟩
  rcases (R.toShape.side_nonneg hp).eq_or_lt with he|hl
  · exact Or.inl (R.side_nonzero p ⟨hp,he.symm⟩)
  · exact Or.inr hl

theorem U_W : c.U ⊆ R.W := fun _ h => h.1.1.1

theorem side_nonzero (hp : p ∈ c.U) (h : R.sideFunction p ≤ 0) : p.2 ≠ 0 :=
  hp.1.2.resolve_right (not_lt.mpr h)

/-- Only the optical function needs a smooth continuation differing
from its given representative. -/
def extended : c.Index → ChartPoint → ℝ
  | .inl i => c.f (.inl i)
  | .inr (.inl o) => fun p => o.val.1.extension p - o.val.2
  | .inr (.inr s) => c.f (c.bottom s)

theorem agrees (i : c.Index) : EqOn (c.extended i) (c.f i) R.O := by
  rcases i with i|o|s
  · exact fun _ _ => rfl
  · intro p hp
    exact congrArg (· - o.val.2) (o.val.1.extension_eq hp)
  · exact fun _ _ => rfl

theorem cut_eq : {p ∈ c.U | ∀ i, 0 ≤ c.extended i p} = c.D := by
  ext p
  constructor
  · rintro ⟨hp,hf⟩
    have hu : p.1 ≤ c.ell := sub_nonneg.mp (hf c.top)
    have hO : p ∈ R.O := ⟨c.U_W hp,fun _ => hu.trans c.le_final⟩
    exact (c.mem_iff p).mpr ⟨hO,fun i => (c.agrees i hO) ▸ hf i⟩
  · intro hp
    have h := (c.mem_iff p).mp hp
    exact ⟨c.omega_sub (c.subset hp),fun i => (c.agrees i h.1).symm ▸ h.2 i⟩

open scoped Classical in
def W (i : c.Index) := if i = c.side then c.U ∩ {p | p.2 ≠ 0} else c.U

theorem openW (i : c.Index) : IsOpen (c.W i) := by
  unfold W
  split
  · exact c.openU.inter (isClosed_singleton.isOpen_compl.preimage continuous_snd)
  · exact c.openU

theorem W_sub (i : c.Index) : c.W i ⊆ c.U := by
  unfold W
  split
  · exact inter_subset_left
  · exact Subset.rfl

theorem W_nonpos (i : c.Index) (hp : p ∈ c.U) (h : c.extended i p ≤ 0) : p ∈ c.W i := by
  unfold W
  split
  · rename_i he
    subst i
    exact ⟨hp,c.side_nonzero hp h⟩
  · exact hp

theorem continuous_extended (i : c.Index) : ContinuousOn (c.extended i) c.U := by
  refine c.cases (P := fun i => ContinuousOn (c.extended i) c.U)
    ?_ ?_ ?_ (fun o => ?_) (fun s => ?_) i
  · exact continuous_fst.continuousOn.sub (R.height_smooth.continuousOn.comp
      continuous_snd.continuousOn fun _ hp => hp.1.1.2)
  · exact continuousOn_const.sub continuous_fst.continuousOn
  · exact (continuousOn_const.sub continuous_snd.continuousOn.norm).sub
      (continuousOn_const.mul continuous_fst.continuousOn)
  · exact (o.val.1.extension_smooth.continuousOn.mono c.U_W).sub continuousOn_const
  · exact continuous_fst.continuousOn.sub continuousOn_const

theorem smooth_extended (i : c.Index) : ContDiffOn ℝ ∞ (c.extended i) (c.W i) := by
  refine c.cases (P := fun i => ContDiffOn ℝ ∞ (c.extended i) (c.W i))
    ?_ ?_ ?_ (fun o => ?_) (fun s => ?_) i
  · exact contDiffOn_fst.sub (R.height_smooth.comp contDiffOn_snd
      (fun _ hp => (c.W_sub c.graph hp).1.1.2))
  · exact contDiffOn_const.sub contDiffOn_fst
  · refine (c.openW c.side).contDiffOn_iff.mpr fun p hp => R.side_smooth ?_
    simp only [W,if_true] at hp
    exact hp.2
  · exact (o.val.1.extension_smooth.mono ((c.W_sub _).trans c.U_W)).sub contDiffOn_const
  · exact contDiffOn_fst.sub contDiffOn_const

end Restrictions
end Curvature.Bel
