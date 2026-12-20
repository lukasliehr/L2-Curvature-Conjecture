import Curvature.Weighted.Tests
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Weighted functions as classes in a closed subspace

Lemma 5.12, `st:weighted:complete`. Prove both directions of the range
description, injectivity modulo restricted null sets, equality of norms,
and completeness of the space, including order zero and empty domains.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions

noncomputable section

namespace Curvature.Weighted

abbrev Hs (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (Ω : Region) (s : ℕ) (δ : ℝ) :=
  ↥(graph 𝕜 E Ω s δ)

abbrev L2 (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (Ω : Region) (δ : ℝ) :=
  Hs 𝕜 E Ω 0 δ

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] {Ω : Region} {s : ℕ} {δ : ℝ}

/-- The graph is cut out by precisely the distributional equalities,
with the zeroth entry giving the original field. -/
theorem mem_graph_iff (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (u : Tuple Ω s E) (δ : ℝ) :
    u ∈ graph 𝕜 E Ω s δ ↔ ∀ α : JetIndex s,
      Sobolev.HasWeakPartial Ω α.val (unweight δ 0 (u (zeroIndex s)))
        (unweight δ α.val (u α)) := by
  rw [mem_graph]
  constructor
  · intro h α
    refine ⟨(unweight_local _ _ _).locallyIntegrable, (unweight_local _ _ _).locallyIntegrable, ?_⟩
    intro φ
    have he := (weakTest_eq_zero 𝕜 δ α φ u).mp (h α φ)
    rw [Sobolev.test_integral_eq, Sobolev.test_integral_eq, degree] at he
    rw [Sobolev.coordinateDirections_length]
    exact he
  · intro h α φ
    exact (weakTest_eq_zero 𝕜 δ α φ u).mpr ((h α).equation φ)

namespace Hs

instance completeSpace [CompleteSpace E] : CompleteSpace (Hs 𝕜 E Ω s δ) :=
  (graph_closed 𝕜 E Ω s δ).isComplete.completeSpace_coe

/-- A representative of the class. Its values outside the domain are unused. -/
def repr (u : Hs 𝕜 E Ω s δ) := unweight δ 0 (u.val (zeroIndex s))

theorem weak (u : Hs 𝕜 E Ω s δ) (α : JetIndex s) :
    Sobolev.HasWeakPartial Ω α.val (repr u) (unweight δ α.val (u.val α)) :=
  (mem_graph_iff 𝕜 _ _).mp u.property α

theorem localSobolev (u : Hs 𝕜 E Ω s δ) : LocalSobolev Ω s (repr u) :=
  ⟨unweight_local _ _ _, fun α => ⟨_, unweight_local _ _ _, weak u α⟩⟩

theorem repr_add (u v : Hs 𝕜 E Ω s δ) :
    repr (u + v) =ᵐ[vol Ω] repr u + repr v := by
  filter_upwards [Lp.coeFn_add (u.val (zeroIndex s)) (v.val (zeroIndex s))] with x hx
  change _ • (u.val (zeroIndex s) + v.val (zeroIndex s)) x = _
  rw [hx, Pi.add_apply, smul_add]
  rfl

theorem repr_smul (c : 𝕜) (u : Hs 𝕜 E Ω s δ) :
    repr (c • u) =ᵐ[vol Ω] c • repr u := by
  filter_upwards [Lp.coeFn_smul c (u.val (zeroIndex s))] with x hx
  change _ • (c • u.val (zeroIndex s)) x = _
  rw [hx, Pi.smul_apply, smul_comm]
  rfl

variable [CompleteSpace E]

theorem derivative_eq (u : Hs 𝕜 E Ω s δ) (α : JetIndex s) :
    derivative Ω α.val (repr u) =ᵐ[vol Ω] unweight δ α.val (u.val α) :=
  derivative_unique (weak u α)

theorem weighted_eq (u : Hs 𝕜 E Ω s δ) (α : JetIndex s) :
    weightedPartial Ω δ α.val (repr u) =ᵐ[vol Ω] u.val α := by
  filter_upwards [derivative_eq u α] with x hx
  rw [weightedPartial, hx, unweight, smul_inv_smul₀ (factor_pos _ _ _).ne']

theorem mem (u : Hs 𝕜 E Ω s δ) : MemWeighted Ω s δ (repr u) :=
  ⟨localSobolev u, weightedNorm_finite_iff.mpr fun α =>
    (eLpNorm_congr_ae (weighted_eq u α)).trans_lt (Lp.memLp _).2⟩

theorem ext {u v : Hs 𝕜 E Ω s δ} (he : repr u =ᵐ[vol Ω] repr v) : u = v := by
  refine Subtype.ext (PiLp.ext fun α => Lp.ext ?_)
  exact (weighted_eq u α).symm.trans (((localSobolev u).weightedPartial_congr he α).trans
    (weighted_eq v α))

theorem norm_sq (u : Hs 𝕜 E Ω s δ) :
    ENNReal.ofReal (‖u‖ ^ 2) = normSq Ω s δ (repr u) := by
  change ENNReal.ofReal (‖u.val‖ ^ 2) = _
  rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eLpNorm_congr_ae (weighted_eq u α), ENNReal.ofReal_pow (norm_nonneg _),
    Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

theorem norm_eq (u : Hs 𝕜 E Ω s δ) :
    ‖u‖ = (weightedNorm Ω s δ (repr u)).toReal := by
  apply (sq_eq_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).mp
  rw [← ENNReal.toReal_pow, weightedNorm_sq, ← norm_sq,
    ENNReal.toReal_ofReal (sq_nonneg _)]

end Hs

variable [CompleteSpace E] {f : X → E}

namespace MemWeighted

def tuple (h : MemWeighted Ω s δ f) : Tuple Ω s E :=
  WithLp.toLp 2 fun α => (h.partial_mem α).toLp _

theorem tuple_ae (h : MemWeighted Ω s δ f) (α : JetIndex s) :
    unweight δ α.val (h.tuple α) =ᵐ[vol Ω] derivative Ω α.val f := by
  have he : ⇑(h.tuple α) =ᵐ[vol Ω] weightedPartial Ω δ α.val f := (h.partial_mem α).coeFn_toLp
  filter_upwards [he] with x hx
  rw [unweight, hx, weightedPartial, inv_smul_smul₀ (factor_pos _ _ _).ne']

theorem tuple_zero (h : MemWeighted Ω s δ f) :
    unweight δ 0 (h.tuple (zeroIndex s)) =ᵐ[vol Ω] f := by
  simpa only [zeroIndex_val, derivative_zero] using h.tuple_ae (zeroIndex s)

variable (𝕜)

/-- Every finite class supplies a tuple of weighted derivatives satisfying
all the weak tests. -/
def toHs (h : MemWeighted Ω s δ f) : Hs 𝕜 E Ω s δ :=
  ⟨h.tuple, (mem_graph_iff 𝕜 h.tuple δ).mpr fun α =>
    Sobolev.HasWeakDeriv.congr (h.1.weak α) h.tuple_zero.symm (h.tuple_ae α).symm⟩

theorem repr_toHs (h : MemWeighted Ω s δ f) : Hs.repr (h.toHs 𝕜) =ᵐ[vol Ω] f :=
  h.tuple_zero

theorem norm_toHs (h : MemWeighted Ω s δ f) :
    ‖h.toHs 𝕜‖ = (weightedNorm Ω s δ f).toReal := by
  rw [Hs.norm_eq, (Hs.localSobolev _).norm_congr (h.repr_toHs 𝕜)]

end MemWeighted

theorem memWeighted_iff_exists (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] :
    MemWeighted Ω s δ f ↔ ∃ u : Hs 𝕜 E Ω s δ, Hs.repr u =ᵐ[vol Ω] f :=
  ⟨fun h => ⟨h.toHs 𝕜, h.repr_toHs 𝕜⟩, fun ⟨u, h⟩ => (Hs.mem u).congr h⟩

end Curvature.Weighted
