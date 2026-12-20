import Curvature.Extension.Classical.Boundary.Weak.Tests
import Curvature.Measure.Mollifier.Classical
import Curvature.Sobolev.RealEmbedding
import Curvature.Weighted.Products.Localize

/-!
# Local integer estimates of every order give one smooth representative

The representative from local order two is fixed first. At each higher
order a cutoff equal to one on a ball gives a global Fourier Sobolev
class. The latter's continuous representative agrees pointwise on the
open ball with the original one.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Weighted Sobolev

variable {m s : ℕ}

section Derivative

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every multi-index is read in its canonical sorted order. The order
bound enters only through the index type, never in the choice of path. -/
def pathPartial (F : X → Y) (α : JetIndex m) : Y :=
  iteratedFDeriv ℝ (sortedWord α).1.val F 0 (axis ∘ (sortedWord α).2)

theorem pathPartial_bound {F : X → Y} {C : ℝ}
    (h : ∀ n ≤ m, ‖iteratedFDeriv ℝ n F 0‖ ≤ C) (α : JetIndex m) :
    ‖pathPartial F α‖ ≤ C := by
  refine ((iteratedFDeriv ℝ _ F 0).le_opNorm (axis ∘ (sortedWord α).2)).trans ?_
  simpa only [Function.comp_apply, norm_axis, Finset.prod_const_one, mul_one] using
    h _ (Nat.le_of_lt_succ (sortedWord α).1.isLt)

theorem pathPartial_sum {F : X → Y} {C : ℝ}
    (h : ∀ n ≤ m, ‖iteratedFDeriv ℝ n F 0‖ ≤ C) :
    (∑ α : JetIndex m, ‖pathPartial F α‖) ≤ Fintype.card (JetIndex m) * C := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun α _ ↦ pathPartial_bound h α)

theorem pathPartial_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : Y →L[ℝ] Z) {F : X → Y} (hF : ContDiffAt ℝ ∞ F 0) (α : JetIndex m) :
    pathPartial (T ∘ F) α = T (pathPartial F α) := by
  unfold pathPartial
  rw [T.iteratedFDeriv_comp_left hF (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)]
  rfl

end Derivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem smooth_representative_of_local {f : X → E} [FiniteDimensional ℝ E]
    (h : ∀ m : ℕ, LocalSobolev ⊤ m f) :
    ∃! v : X → E, ContDiff ℝ ∞ v ∧ v =ᵐ[volume] f := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨v, ⟨hv, he⟩, _⟩ := (h 2).exists_continuous_two
  refine ⟨v, ⟨contDiff_infty.mpr (fun k ↦ ?_), he⟩, fun g hg ↦
    Measure.eq_of_ae_eq (hg.2.trans he.symm) hg.1.continuous hv⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let R := ‖x‖+1
  have ht := truncation_properties (by positivity : 0 < R)
  have hc := (h (k+2)).compact_multiplier ht.1 (r := 2*R) (fun y hy ↦ ht.2.2.2.2 y hy.le)
  obtain ⟨w, hw, -⟩ := hc.exists_realSpace
  have hs : (k : ℝ) + (↑(3:ℕ) : ℝ) / 2 < ((k+2:ℕ):ℝ) := by push_cast; linarith
  have hd := Sobolev.Hs.realRepresentative_contDiff hs w
  have ha := (Sobolev.Hs.realRepresentative_ae
    ((le_add_of_nonneg_left (Nat.cast_nonneg k)).trans_lt hs) w _).trans hw
  have hh : v =ᵐ[vol (Weighted.ball R)] Sobolev.Hs.realRepresentative w := by
    filter_upwards [ae_restrict_of_ae he, ae_restrict_of_ae ha,
      ae_restrict_mem (Weighted.ball R).isOpen.measurableSet] with y hy hy' hyr
    rw [hy, hy', ht.2.2.2.1 y (le_of_lt hyr), one_smul]
  have heq := Measure.eqOn_of_ae_eq hh hv.continuousOn hd.continuous.continuousOn
    (by rw [(Weighted.ball R).isOpen.interior_eq]; exact subset_closure)
  exact hd.contDiffAt.congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem ((Weighted.ball R).isOpen.mem_nhds
      (show ‖x‖ < R from lt_add_of_pos_right _ zero_lt_one)))

variable [CompleteSpace E] {ν : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι}
    {u : Space L E ν} {F : X → Space L E ν}

theorem translation_partial (hF : ContDiffAt ℝ ∞ F 0)
    (he : ∀ᶠ h in 𝓝 0, (F h).repr =ᵐ[volume] translate h u.repr) (α : JetIndex m) :
    HasWeakPartial ⊤ α.val u.repr (pathPartial F α).repr := by
  have h := translation_weak hF he (sortedWord α).2
  have hh : Weighted.multiplicity (sortedWord α).2 = α.val :=
    congrArg Subtype.val (toIndex_sortedWord α)
  rw [hh] at h
  exact h

theorem translation_local (hF : ContDiffAt ℝ ∞ F 0)
    (he : ∀ᶠ h in 𝓝 0, (F h).repr =ᵐ[volume] translate h u.repr) (m : ℕ) :
    LocalSobolev ⊤ m u.repr :=
  ⟨u.mem.1.localL2, fun α ↦ ⟨_, (pathPartial F α).mem.1.localL2, translation_partial hF he α⟩⟩

theorem translation_smooth [FiniteDimensional ℝ E] (hF : ContDiffAt ℝ ∞ F 0)
    (he : ∀ᶠ h in 𝓝 0, (F h).repr =ᵐ[volume] translate h u.repr) :
    ∃! v : X → E, ContDiff ℝ ∞ v ∧ v =ᵐ[volume] u.repr :=
  smooth_representative_of_local (translation_local hF he)

theorem translation_partial_repr (hF : ContDiffAt ℝ ∞ F 0)
    (he : ∀ᶠ h in 𝓝 0, (F h).repr =ᵐ[volume] translate h u.repr)
    {v : X → E} (hv : ContDiff ℝ ∞ v) (hv' : v =ᵐ[volume] u.repr) (α : JetIndex m) :
    (pathPartial F α).repr =ᵐ[volume] directional (coordinateDirections α.val) v := by
  have hm := translation_partial hF he α
  have hs := hasWeakPartial_of_contDiffOn (Ω := ⊤) hv.contDiffOn α.val
  have hh := HasWeakDeriv.unique hm (HasWeakDeriv.congr hs (ae_restrict_of_ae hv') EventuallyEq.rfl)
  simpa only [Opens.coe_top, Measure.restrict_univ] using hh

end Curvature.Extension.Classical.Boundary
