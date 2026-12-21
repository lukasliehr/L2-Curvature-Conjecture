import Curvature.Einstein.State.Graph.Isometry

/-!
# Time regularity of all spatial derivatives

Projection to an L² slot and reconstruction by the graph adjoint
both preserve the specified time order on the original set. In
particular no assumption on endpoints or on the interior of that set
is needed here.

See `st:fd029-3:jet-products`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration
open Sobolev (axis MultiIndex Hs L2Class indices)
open Weighted (JetIndex MemSobolev)

variable {I : Set ℝ} {k : ℕ∞} {m : ℕ} {t : ℝ}

section Linear

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u : Field V}

theorem L2Path.linear (h : L2Path I k u) (A : V →L[ℝ] W) :
    L2Path I k (fun t x => A (u t x)) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨(A.compLpL 2 volume) ∘ v,(A.compLpL 2 volume).contDiff.comp_contDiffOn hv,
    fun r hr => ?_⟩
  exact (A.coeFn_compLp' (v r)).trans ((he _ hr).fun_comp A)

theorem jets_linear (A : V →L[ℝ] W) (α : MultiIndex 3) (hu : ContDiff ℝ ∞ (u t)) :
    jets α (fun r x => A (u r x)) t = A ∘ jets α u t := by
  change Mixed.derivs axis α (A ∘ u t) = A ∘ Mixed.derivs axis α (u t)
  induction α using Mixed.index_induction with
  | base => simp
  | step α i ih =>
    funext x
    have hc := (Mixed.smooth_derivs axis hu.contDiffOn isOpen_univ α).contDiffAt
      (univ_mem (f := 𝓝 x))
    rw [Mixed.derivs_step _ (A.contDiff.comp hu).contDiffOn isOpen_univ _ _ (mem_univ _),
      Function.comp_apply,Mixed.derivs_step _ hu.contDiffOn isOpen_univ _ _ (mem_univ _),ih,
      (A.hasFDerivAt.comp x (hc.differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl

end Linear

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {u : Field V}

theorem memSobolev_of_l2_jets {f : Domain → V} (hs : ContDiff ℝ ∞ f)
    (hj : ∀ α : JetIndex m, MemLp (Mixed.derivs axis α.val f) 2 volume) :
    MemSobolev ⊤ m f := by
  apply memSobolev_of_jets (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn
  intro α
  rw [Weighted.vol,TopologicalSpace.Opens.coe_top,Measure.restrict_univ,← Mixed.derivs_axis]
  exact hj α

namespace Curve
variable (h : Curve I k u)

theorem jet_represents (m : ℕ) {α : MultiIndex 3} (ha : α ∈ indices 3 m) (ht : t ∈ I) :
    (Graph.part m α (h.atOrder m t) : Domain → V) =ᵐ[volume] jets α u t :=
  Graph.represents ha (h.smooth ht) (h.represents m ht)

include h in
theorem l2_jets_of_mem (m : ℕ) {α : MultiIndex 3} (ha : α ∈ indices 3 m) :
    L2Path I k (jets α u) :=
  ⟨Graph.part m α ∘ h.atOrder m,
    (Graph.part m α).contDiff.comp_contDiffOn (h.regular m),fun _ ht => h.jet_represents m ha ht⟩

include h in
theorem l2_jets (α : MultiIndex 3) : L2Path I k (jets α u) :=
  h.l2_jets_of_mem (∑ i, α i) (Sobolev.mem_indices.mpr le_rfl)

include h in
theorem memLp_jet (α : MultiIndex 3) (ht : t ∈ I) : MemLp (jets α u t) 2 volume := by
  obtain ⟨v,_,he⟩ := h.l2_jets α
  exact (Lp.memLp (v t)).ae_eq (he t ht)

include h in
theorem memSobolev (m : ℕ) (ht : t ∈ I) : MemSobolev ⊤ m (u t) :=
  memSobolev_of_l2_jets (h.smooth ht) (fun α => h.memLp_jet α.val ht)

theorem of_jets (hs : ∀ t ∈ I, ContDiff ℝ ∞ (u t))
    (hj : ∀ α, L2Path I k (jets α u)) : Curve I k u := by
  refine ⟨fun r hr => (hs r hr).continuous,fun m => ?_⟩
  choose v hv he using fun α : JetIndex m => hj α.val
  let w (r : ℝ) (α : JetIndex m) := v α r
  have hw : ContDiffOn ℝ k w I := contDiffOn_pi.mpr hv
  refine ⟨Graph.decode m ∘ w,(Graph.decode m).contDiff.comp_contDiffOn hw,fun r hr => ?_⟩
  have h₀ : MemSobolev ⊤ m (u r) := memSobolev_of_l2_jets (hs _ hr)
    (fun α => (Lp.memLp (v α r)).ae_eq (he α r hr))
  obtain ⟨z,hz,_⟩ := h₀.exists_realSpace
  rw [Function.comp_apply,Graph.decode_represents (hs r hr) hz (w r) (fun α => he α r hr)]
  exact hz

theorem iff_jets :
    Curve I k u ↔ (∀ t ∈ I, ContDiff ℝ ∞ (u t)) ∧ ∀ α, L2Path I k (jets α u) :=
  ⟨fun h => ⟨fun _ ht => h.smooth ht,h.l2_jets⟩,fun h => of_jets h.1 h.2⟩

include h in
theorem linear (A : V →L[ℝ] W) : Curve I k (fun t x => A (u t x)) := by
  apply of_jets (fun _ ht => A.contDiff.comp (h.smooth ht))
  intro α
  obtain ⟨v,hv,he⟩ := (h.l2_jets α).linear A
  refine ⟨v,hv,fun r hr => ?_⟩
  exact (he r hr).trans (EventuallyEq.of_eq (jets_linear A α (h.smooth hr)).symm)

end Curve
end Curvature.Einstein.Iteration
