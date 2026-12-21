import Curvature.Sobolev.RealSobolev
import Curvature.Sobolev.SmoothWeak

/-!
# The integer derivative norms of selected phase profiles

Remark 66.2 (`st:initial-bounds:selected-phase:background`), item (1).
The weak derivative classes are given on the whole space. The
multi-index sum includes order zero exactly once and has coefficient
one throughout at order one.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.Selected.Background
open Sobolev (L2Class Domain Hs MultiIndex indices coefficient HasWeakPartial HasL2Partials)

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E]

def W (k : ℕ) (g : MultiIndex d → L2Class d E) :=
  √(∑ α ∈ indices d k, ‖g α‖ ^ 2)

theorem W_sq (k : ℕ) (g : MultiIndex d → L2Class d E) :
    W k g ^ 2 = ∑ α ∈ indices d k, ‖g α‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem coefficient_one {α : MultiIndex d} (ha : α ∈ indices d 1) :
    coefficient 1 α = 1 := by
  refine le_antisymm ?_ (Sobolev.coefficient_pos 1 _)
  rw [Sobolev.coefficient_factorial ha]
  exact Nat.div_le_self _ _

theorem compare (g : MultiIndex d → L2Class d E) {N : ℝ} (hn : 0 ≤ N)
    (he : N^2 = ∑ α ∈ indices d k, (coefficient k α : ℝ) * ‖g α‖^2) :
    W k g ≤ N ∧ N ≤ ((d:ℝ)+1)^((k:ℝ)/2) * W k g ∧ (k = 1 → N = W k g) := by
  obtain ⟨hl,hu⟩ := Sobolev.sum_norm_bounds (m := k) g
  have hw : 0 ≤ W k g := Real.sqrt_nonneg _
  refine ⟨le_of_sq_le_sq ?_ hn,le_of_sq_le_sq ?_ (by positivity),?_⟩
  · rw [W_sq,he]
    exact hl
  · rw [mul_pow,W_sq,he,← Real.rpow_mul_natCast (by positivity : 0 ≤ (d:ℝ)+1),
      Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.rpow_natCast]
    exact hu
  · rintro rfl
    apply (sq_eq_sq₀ hn hw).mp
    rw [he,W_sq]
    exact Finset.sum_congr rfl fun α ha => by rw [coefficient_one ha,Nat.cast_one,one_mul]

theorem classical [NormedSpace ℝ E] {f : Domain d → E} (hf : ContDiff ℝ ∞ f)
    (α : MultiIndex d) : HasWeakPartial ⊤ α f
      (Sobolev.directional (Sobolev.coordinateDirections α) f) :=
  (Sobolev.classical_weak (U := ⊤)
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (∑ i, α i))).contDiffOn α le_rfl).1

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] InnerProductSpace.complexToReal

theorem complex_integer {f : L2Class d E} {g : MultiIndex d → L2Class d E}
    (hg : ∀ α ∈ indices d k, HasWeakPartial ⊤ α f (g α)) :
    ∃ u : Hs (k:ℝ) d E, Hs.physical (Nat.cast_nonneg k) u = f ∧ W k g ≤ ‖u‖ ∧
      ‖u‖ ≤ ((d:ℝ)+1)^((k:ℝ)/2) * W k g ∧ (k = 1 → ‖u‖ = W k g) := by
  have h : HasL2Partials k f := fun α ha => ⟨g α,hg α ha⟩
  obtain ⟨u,hu⟩ := (Hs.mem_integer_iff k f).mpr h
  refine ⟨u,hu,compare g (norm_nonneg _) (Hs.integer_norm_sq ?_)⟩
  rwa [hu]

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_integer {f : L2Class d E} {g : MultiIndex d → L2Class d E}
    (hg : ∀ α ∈ indices d k, HasWeakPartial ⊤ α f (g α)) :
    ∃ u : Hs.realSpace (k:ℝ) d E, Hs.realPhysical (Nat.cast_nonneg k) u = f ∧ W k g ≤ ‖u‖ ∧
      ‖u‖ ≤ ((d:ℝ)+1)^((k:ℝ)/2) * W k g ∧ (k = 1 → ‖u‖ = W k g) := by
  have h : HasL2Partials k f := fun α ha => ⟨g α,hg α ha⟩
  obtain ⟨u,hu⟩ := (Hs.mem_real_integer_iff k f).mpr h
  refine ⟨u,hu,compare g (norm_nonneg _) (Hs.real_integer_norm_sq ?_)⟩
  rwa [hu]

theorem real_weak {f g : L2Class d E} (α : MultiIndex d) :
    HasWeakPartial ⊤ α (Sobolev.embedL2 f) (Sobolev.embedL2 g) ↔ HasWeakPartial ⊤ α f g :=
  Sobolev.weakDeriv_embedL2_iff (Sobolev.coordinateDirections α) _ _

end Real
end Curvature.Initial.Selected.Background
