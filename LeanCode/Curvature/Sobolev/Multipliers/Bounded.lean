import Curvature.Connection.Buffer.Jets
import Curvature.Sobolev.WeakClosure
import Curvature.Weighted.WeakCalculus.Partial

/-!
# The Banach space of bounded fields with bounded weak derivatives

Lemma 7.27 (`st:fm007-2:multipliers`), the space `W^{m,∞}`. An element is its list of weak
derivatives through order `m` in the finite product of the `L^∞` spaces with the maximum norm.
Limits in `L^∞` are limits in `L¹` on compact sets, so the list range is closed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sobolev.Multipliers

open Weighted (X Index JetIndex degree)
open Connection.Buffer (zero)

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Essentially bounded classes on `ℝ³`. -/
abbrev LInf (E : Type*) [NormedAddCommGroup E] := Lp E ⊤ (volume : Measure X)

theorem LInf.locallyIntegrable (f : LInf E) :
    LocallyIntegrableOn f ((⊤ : Opens X) : Set X) volume :=
  ((Lp.memLp f).locallyIntegrable le_top).locallyIntegrableOn _

/-- Convergence in `L^∞` gives convergence in `L¹` on compact sets. -/
theorem LInf.tendsto_local {ι : Type*} {l : Filter ι} {F : ι → LInf E} {f : LInf E}
    (h : Tendsto F l (𝓝 f)) : TendstoLocalL1 ⊤ (fun i => ⇑(F i)) l f := by
  intro K _ hK
  have h₁ : Tendsto (fun i => eLpNorm (⇑(F i) - ⇑f) ⊤ volume * volume K) l (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' F f).mp h) (Or.inr hK.measure_lt_top.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun i => ?_
  refine (lintegral_mono_ae (ae_restrict_of_ae (ae_le_eLpNormEssSup (f := ⇑(F i) - ⇑f)))).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, eLpNorm_exponent_top]

variable [InnerProductSpace ℝ E]

/-- The lists of weak derivatives through order `m` of bounded fields. -/
def W (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (JetIndex m → LInf E) where
  carrier := {u | ∀ α : JetIndex m, HasWeakPartial ⊤ α.val (u (zero m)) (u α)}
  zero_mem' := fun α => by
    have h : HasWeakPartial ⊤ α.val (fun _ : X => (0 : E)) (fun _ => 0) :=
      ⟨locallyIntegrableOn_const _, locallyIntegrableOn_const _, fun φ => by simp⟩
    exact h.congr (ae_restrict_of_ae (Lp.coeFn_zero E ⊤ volume).symm)
      (ae_restrict_of_ae (Lp.coeFn_zero E ⊤ volume).symm)
  add_mem' := fun {u v} hu hv α => (HasWeakDeriv.add (hu α) (hv α)).congr
    (ae_restrict_of_ae (Lp.coeFn_add _ _).symm) (ae_restrict_of_ae (Lp.coeFn_add _ _).symm)
  smul_mem' := fun c u hu α => (HasWeakDeriv.smul (hu α) c).congr
    (ae_restrict_of_ae (Lp.coeFn_smul _ _).symm) (ae_restrict_of_ae (Lp.coeFn_smul _ _).symm)

namespace W

theorem mem_iff {u : JetIndex m → LInf E} :
    u ∈ W m E ↔ ∀ α : JetIndex m, HasWeakPartial ⊤ α.val (u (zero m)) (u α) := Iff.rfl

/-- The list range is closed in the finite product. -/
theorem closed (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsClosed (W m E : Set (JetIndex m → LInf E)) := by
  apply IsSeqClosed.isClosed
  intro u v hu hv α
  have ht (β : JetIndex m) : TendstoLocalL1 ⊤ (fun n => ⇑(u n β)) atTop (v β) :=
    LInf.tendsto_local (((continuous_apply β).tendsto v).comp hv)
  exact HasWeakDeriv.closed_one (fun n => hu n α) (LInf.locallyIntegrable _)
    (LInf.locallyIntegrable _) (ht _) (ht _)

instance complete [CompleteSpace E] : CompleteSpace (W m E) :=
  (closed m E).isComplete.completeSpace_coe

/-- The derivative slot of a multi-index. -/
def read (α : JetIndex m) : W m E →L[ℝ] LInf E :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIndex m => LInf E) α).comp (W m E).subtypeL

/-- The bounded class itself. -/
def value (m : ℕ) : W m E →L[ℝ] LInf E := read (zero m)

theorem weak_partial (u : W m E) (α : JetIndex m) :
    HasWeakPartial ⊤ α.val (value m u) (read α u) := u.property α

/-- The norm is the maximum of the essential suprema of the derivatives. -/
theorem norm_eq (u : W m E) :
    ‖u‖ = Finset.univ.sup' ⟨zero m, Finset.mem_univ _⟩ (fun α => ‖read α u‖) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun α _ => norm_le_pi_norm u.val α)
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg (read (zero m) u)).trans
    (Finset.le_sup' (fun α => ‖read α u‖) (Finset.mem_univ (zero m))))).mpr fun α => ?_
  exact Finset.le_sup' (fun α => ‖read α u‖) (Finset.mem_univ α)

theorem read_norm_le (α : JetIndex m) (u : W m E) : ‖read α u‖ ≤ ‖u‖ := norm_le_pi_norm u.val α

variable [CompleteSpace E]

/-- An element is determined by its class. -/
theorem ext {u v : W m E} (h : value m u = value m v) : u = v := by
  refine Subtype.ext (funext fun α => Lp.ext ?_)
  have hu := weak_partial u α
  rw [h] at hu
  simpa only [Opens.coe_top, Measure.restrict_univ] using! hu.unique (weak_partial v α)

theorem value_injective (m : ℕ) : Function.Injective (value (E := E) m) := fun _ _ => ext

omit [CompleteSpace E] in
/-- The classes are those whose weak derivatives through order `m` are bounded. -/
theorem exists_iff (f : LInf E) : (∃ u : W m E, value m u = f) ↔
    ∀ α : Index, degree α ≤ m → ∃ g : LInf E, HasWeakPartial ⊤ α f g := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨u, rfl⟩ α hα
    exact ⟨_, weak_partial u ⟨α, Weighted.mem_indices.mpr hα⟩⟩
  · classical
    choose g hg using fun α : JetIndex m => h α.val (Weighted.mem_indices.mp α.property)
    let u : JetIndex m → LInf E := Function.update g (zero m) f
    have hu : u (zero m) = f := Function.update_self (zero m) f g
    refine ⟨⟨u, fun α => ?_⟩, hu⟩
    rw [hu]
    by_cases hα : α = zero m
    · subst hα
      rw [hu]
      have h₀ : HasWeakDeriv volume (⊤ : Opens X) [] f f :=
        HasWeakDeriv.refl (LInf.locallyIntegrable f)
      rw [← coordinateDirections_zero 3] at h₀
      exact h₀
    · rw [show u α = g α from Function.update_of_ne hα f g]
      exact hg α

end W
end Curvature.Sobolev.Multipliers
