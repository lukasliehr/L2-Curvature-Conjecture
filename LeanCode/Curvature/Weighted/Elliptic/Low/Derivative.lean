import Curvature.Weighted.Elliptic.Low.Pieces
import Curvature.Green.Weak

/-!
# The intrinsic weak differential of a scalar atlas class

In `st:fm016-3:low-derivatives`, a partition member contributes
its weak chart derivative, pulled back to a covector and extended by
zero. Test the sum in every smooth chart by the weak chain rule on
the overlap and weak locality off the support.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Green (Covector entries)
open Sobolev (HasWeakDeriv axis)
open Mixed (unitIndex)

namespace CoreAtlas
variable (A : CoreAtlas M) {u : M → ℝ} {c : OpenPartialHomeomorph M X}

def contribution (q : A.Index) (u : M → ℝ) : Covector M := by
  classical
  exact fun p => if p ∈ (A.chart q).source then
    (Graph.first ⊤ (A.scalarPiece u q) (A.chart q p)).comp (mfderiv I I (A.chart q) p)
    else 0

def differential (u : M → ℝ) : Covector M := ∑ q, A.contribution q u

theorem contribution_on (q : A.Index) (u : M → ℝ) {p : M} (hp : p ∈ (A.chart q).source) :
    A.contribution q u p =
      (Graph.first ⊤ (A.scalarPiece u q) (A.chart q p)).comp (mfderiv I I (A.chart q) p) :=
  if_pos hp

theorem contribution_off (q : A.Index) (u : M → ℝ) {p : M} (hp : p ∉ (A.chart q).source) :
    A.contribution q u p = 0 := if_neg hp

theorem contribution_entries (q : A.Index) (u : M → ℝ) {x : X} (hx : x ∈ (A.chart q).target) :
    entries (A.chart q) (A.contribution q u) x = gradient ⊤ (A.scalarPiece u q) x := by
  obtain ⟨p,hp,rfl⟩ := (A.chart q).surjOn hx
  refine PiLp.ext fun i => ?_
  change A.contribution q u ((A.chart q).symm (A.chart q p))
    (mfderiv I I (A.chart q).symm (A.chart q p) (axis i)) = _
  rw [(A.chart q).left_inv hp,A.contribution_on q u hp,ContinuousLinearMap.comp_apply]
  have hi := (Atlas.differential (A.atlas q) hp).apply_symm_apply (axis i)
  rw [Atlas.differential_apply,Atlas.differential_symm_apply] at hi
  exact (congrArg (Graph.first ⊤ (A.scalarPiece u q) (A.chart q p)) hi).trans
    (Graph.first_axis i _)

theorem contribution_transition (q : A.Index) (u : M → ℝ) (hc : c ∈ maximalAtlas I ∞ M)
    {x : X} (hx : x ∈ (c.symm.trans (A.chart q)).source) (i : Fin 3) :
    entries c (A.contribution q u) x i =
    Graph.compFirst (c.symm.trans (A.chart q)) (Graph.first ⊤ (A.scalarPiece u q)) x (axis i) := by
  have hs : c.symm x ∈ (A.chart q).source := hx.2
  have ht : x ∈ c.target := hx.1
  have he := mfderiv_comp x
    ((contMDiffAt_of_mem_maximalAtlas (A.atlas q) hs).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas hc ht).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  change A.contribution q u (c.symm x) (mfderiv I I c.symm x (axis i)) =
    Graph.first ⊤ (A.scalarPiece u q) (A.chart q (c.symm x))
      (fderiv ℝ (A.chart q ∘ c.symm) x (axis i))
  rw [A.contribution_on q u hs,he]
  rfl

theorem contribution_overlap (hu : LocalScalar 2 u) (q : A.Index)
    (hc : c ∈ maximalAtlas I ∞ M) (i : Fin 3) :
    let P := c.symm.trans (A.chart q)
    HasWeakDeriv volume (Graph.src P) [axis i] ((A.ζ q * u) ∘ c.symm)
      (fun x => entries c (A.contribution q u) x i) := by
  intro P
  let z := A.scalarPiece u q
  have h := ((A.scalarPiece_local hu q).of_le (by decide : 1 ≤ 2)).weak_one
  have hr : Graph.WeakOne (Graph.tgt P) 2 z (Graph.first ⊤ z) :=
    ⟨h.value.mono (subset_univ _),fun j => (h.first j).mono (subset_univ _),
      fun j => (h.weak j).restrict le_top⟩
  have hw := (hr.comp le_rfl (transition hc (A.atlas q))
    ((transition (A.atlas q) hc).of_le (by simp))).weak i
  refine hw.congr ?_ ?_
  · filter_upwards [ae_restrict_mem P.open_source.measurableSet] with x hx
    change A.scalarPiece u q (A.chart q (c.symm x)) = _
    have hs : c.symm x ∈ (A.chart q).source := hx.2
    rw [A.scalarPiece_on q _ ((A.chart q).map_source hs),(A.chart q).left_inv hs]
    rfl
  · exact (ae_restrict_mem P.open_source.measurableSet).mono fun _ hx =>
      (A.contribution_transition q u hc hx i).symm

theorem contribution_weak (hu : LocalScalar 2 u) (q : A.Index)
    (hc : c ∈ maximalAtlas I ∞ M) (i : Fin 3) :
    HasWeakDeriv volume (target c) [axis i] ((A.ζ q * u) ∘ c.symm)
      (fun x => entries c (A.contribution q u) x i) := by
  let P := c.symm.trans (A.chart q)
  let V : Region := ⟨c.target ∩ c.symm ⁻¹' (tsupport (A.ζ q))ᶜ,
    c.isOpen_inter_preimage_symm (isClosed_tsupport _).isOpen_compl⟩
  have hs : ContDiffOn ℝ ∞ (A.ζ q ∘ c.symm) (target c) :=
    contMDiffOn_iff_contDiffOn.mp ((A.smooth q).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hc))
  have hl : LocalSobolev (target c) 2 ((A.ζ q * u) ∘ c.symm) :=
    (hu c hc).mul_smooth hs
  have h₀ : (A.ζ q * u) ∘ c.symm =ᵐ[vol V] 0 := by
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
    exact mul_eq_zero_of_left (notMem_tsupport_iff_eventuallyEq.mp hx.2).eq_of_nhds _
  have hz := hl.vanish (V := V) inter_subset_left h₀ (α := unitIndex i) (by simp)
  have he := ((hl.first_weak i).restrict (show Graph.src P ≤ target c from inter_subset_left)).unique
    (A.contribution_overlap hu q hc i)
  refine (hl.first_weak i).congr EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem c.open_target.measurableSet,
    ae_restrict_of_ae ((ae_restrict_iff' P.open_source.measurableSet).mp he),
    ae_restrict_of_ae ((ae_restrict_iff' V.isOpen.measurableSet).mp hz)] with x hx hw hv
  by_cases hm : c.symm x ∈ (A.chart q).source
  · exact hw ⟨hx,hm⟩
  change derivative _ _ _ x = A.contribution q u (c.symm x) _
  rw [A.contribution_off q u hm,zero_apply]
  exact hv ⟨hx,fun h => hm (A.support_source q h)⟩

theorem differential_weak (hu : LocalScalar 2 u) (hc : c ∈ maximalAtlas I ∞ M) (i : Fin 3) :
    HasWeakDeriv volume (target c) [axis i] (u ∘ c.symm)
      (fun x => entries c (A.differential u) x i) := by
  have hw := HasWeakDeriv.finset_sum Finset.univ (fun q _ => A.contribution_weak hu q hc i)
  refine hw.congr (.of_forall fun x => ?_) (.of_forall fun x => ?_)
  · simp only [Function.comp_apply,Pi.mul_apply,← Finset.sum_mul,A.partition,one_mul]
  · change (∑ q, A.contribution q u (c.symm x) _) = (∑ q, A.contribution q u) (c.symm x) _
    rw [Finset.sum_apply,sum_apply]

end CoreAtlas
end Curvature.Weighted.Elliptic
