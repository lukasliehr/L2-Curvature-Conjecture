import Curvature.Sobolev.Gradient
import Curvature.Sobolev.RealInteger

/-!
# Real Sobolev density and integer derivatives

`st:fd004-1:real-sobolev`. The real projection is used at every order,
including negative orders. At nonnegative integer orders the inclusion
into the complex target is isometric on the physical classes and each
weak derivative, including the full ordered gradient.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Curvature.Sobolev

variable {d m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The derivative tuple is embedded one component at a time. -/
def embedGradient (G : Gradient d E) : Gradient d (Complexified E) :=
  WithLp.toLp 2 fun i ↦ Complexified.embed (G i)

@[simp] theorem norm_embedGradient (G : Gradient d E) : ‖embedGradient G‖ = ‖G‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [gradient_norm_sq, gradient_norm_sq]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (Complexified.embed.norm_map (G i))

theorem memLp_embedGradient (G : L2Class d (Gradient d E)) :
    MemLp (fun x ↦ embedGradient (G x)) 2 :=
  memLp_piLp_iff.mpr fun i ↦ Complexified.memLp_embed_iff.mpr ((Lp.memLp G).eval_piLp i)

def embedGradientL2 (G : L2Class d (Gradient d E)) : L2Class d (Gradient d (Complexified E)) :=
  (memLp_embedGradient G).toLp _

theorem norm_embedGradientL2 (G : L2Class d (Gradient d E)) :
    ‖embedGradientL2 G‖ = ‖G‖ := by
  have he : ∀ᵐ x ∂volume, ‖embedGradientL2 G x‖ = ‖G x‖ := by
    filter_upwards [(memLp_embedGradient G).coeFn_toLp] with x hx
    rw [embedGradientL2, hx, norm_embedGradient]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.ge))

theorem HasWeakGradient.embed {f : L2Class d E} {G : L2Class d (Gradient d E)}
    (h : HasWeakGradient ⊤ f G) :
    HasWeakGradient ⊤ (embedL2 f) (embedGradientL2 G) := by
  refine ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun j ↦ ?_⟩
  have he := weakDeriv_embed_iff.mpr (h.2 j)
  refine he.congr (ae_restrict_of_ae (embedL2_ae f).symm) (ae_restrict_of_ae ?_)
  filter_upwards [(memLp_embedGradient G).coeFn_toLp] with x hx
  rw [embedGradientL2, hx]
  rfl

namespace Hs

/-- Truncating real Schwartz maps directly gives compact smooth real
approximants at all orders. -/
theorem dense_real_compact (s : ℝ) :
    Dense ((ofRealSchwartz s) '' {φ : 𝓢(Domain d, E) | HasCompactSupport φ}) := by
  intro f
  refine (dense_ofRealSchwartz (E := E) (d := d) s).induction_on f ?_ ?_
  · exact isClosed_closure
  · intro φ
    apply mem_closure_of_tendsto
      (((ofRealSchwartz s).continuous.tendsto φ).comp (truncate_tendsto φ))
    exact (Filter.eventually_gt_atTop 0).mono fun R hR ↦ ⟨_, truncateSchwartz_compact hR φ, rfl⟩

theorem real_integer_norm_sq {u : realSpace (m : ℝ) d E} {g : MultiIndex d → L2Class d E}
    (hg : ∀ α ∈ indices d m,
      HasWeakPartial ⊤ α (realPhysical (Nat.cast_nonneg m) u) (g α)) :
    ‖u‖ ^ 2 = ∑ α ∈ indices d m, (coefficient m α : ℝ) * ‖g α‖ ^ 2 := by
  have hc : ∀ α ∈ indices d m,
      HasWeakPartial ⊤ α (physical (Nat.cast_nonneg m) u.val) (embedL2 (g α)) := by
    intro α hα
    rw [← embedL2_realPhysical]
    exact (weakDeriv_embedL2_iff (coordinateDirections α) _ _).mpr (hg α hα)
  simpa only [norm_embedL2] using! integer_norm_sq (u := u.val)
    (g := fun α ↦ embedL2 (g α)) hc

theorem real_integer_norm_bounds {u : realSpace (m : ℝ) d E} {g : MultiIndex d → L2Class d E}
    (hg : ∀ α ∈ indices d m,
      HasWeakPartial ⊤ α (realPhysical (Nat.cast_nonneg m) u) (g α)) :
    (∑ α ∈ indices d m, ‖g α‖ ^ 2) ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ ((d : ℝ) + 1) ^ m * ∑ α ∈ indices d m, ‖g α‖ ^ 2 := by
  rw [real_integer_norm_sq hg]
  exact sum_norm_bounds _ _

theorem real_exists_gradient (u : realSpace 1 d E) :
    ∃ G : L2Class d (Gradient d E), HasWeakGradient ⊤ (realPhysical zero_le_one u) G := by
  have h (s : ℝ) (hs : 0 ≤ s) (h1 : s = (1 : ℕ)) (v : realSpace s d E) :
      HasL2Partials 1 (realPhysical hs v) := by
    subst s
    exact (mem_real_integer_iff 1 _).mp ⟨v, rfl⟩
  exact hasL2Partials_gradient (h 1 zero_le_one Nat.cast_one.symm u)

theorem real_norm_one_sq {u : realSpace 1 d E} {G : L2Class d (Gradient d E)}
    (hg : HasWeakGradient ⊤ (realPhysical zero_le_one u) G) :
    ‖u‖ ^ 2 = ‖realPhysical zero_le_one u‖ ^ 2 + ‖G‖ ^ 2 := by
  have he := HasWeakGradient.embed hg
  rw [embedL2_realPhysical] at he
  rw [realPhysical_norm, ← norm_embedGradientL2 G]
  exact norm_one_sq he

end Hs
end Curvature.Sobolev
