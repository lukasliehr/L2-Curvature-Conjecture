import Curvature.Wave.SobolevEnergy.Basic

/-!
# Weak spatial partials on the real first-order completion

Extract each partial in the real square-integrable class and use the exact
first-order norm identity to prove continuity. On the Schwartz core these
maps are the classical derivatives.

See `st:wave:sobolev-energy`.
-/

open Filter MeasureTheory Set
open scoped SchwartzMap ContDiff Distributions

noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d q : ℕ}

abbrev value : H d q 1 →L[ℝ] L d q := Hs.realPhysical zero_le_one

private theorem component_exists (j : Fin d) (u : H d q 1) :
    ∃ v : L d q, HasWeakDeriv volume ⊤ [axis j] (value u) v ∧ ‖v‖ ≤ ‖u‖ := by
  obtain ⟨G,hG⟩ := Hs.real_exists_gradient u
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => Eucl q) j
  have he : (P.compLp G : Eucl d → Eucl q) =ᵐ[volume] fun x => G x j := P.coeFn_compLp G
  refine ⟨P.compLp G, (hG.2 j).congr EventuallyEq.rfl (ae_restrict_of_ae he.symm), ?_⟩
  have hb : ‖P.compLp G‖ ≤ ‖G‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [he] with x hx
    rw [hx]
    exact PiLp.norm_apply_le _ _
  refine hb.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [Hs.real_norm_one_sq hG]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem component_unique {j : Fin d} {u : H d q 1} {v w : L d q}
    (hv : HasWeakDeriv volume ⊤ [axis j] (value u) v)
    (hw : HasWeakDeriv volume ⊤ [axis j] (value u) w) : v = w := by
  apply Lp.ext
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hv.unique hw

private theorem add_weak {j : Fin d} {u v : H d q 1} {u' v' : L d q}
    (hu : HasWeakDeriv volume ⊤ [axis j] (value u) u')
    (hv : HasWeakDeriv volume ⊤ [axis j] (value v) v') :
    HasWeakDeriv volume ⊤ [axis j] (value (u+v)) ⇑(u'+v' : L d q) := by
  have h : HasWeakDeriv volume ⊤ [axis j] (⇑(value u) + ⇑(value v)) (⇑u' + ⇑v') := by
    refine ⟨hu.source.add hv.source, hu.target.add hv.target, fun φ => ?_⟩
    simp only [Pi.add_apply, smul_add, integral_add (integrable_test_smul hu.target φ)
      (integrable_test_smul hv.target φ), integral_add (integrable_test_smul hu.source _)
      (integrable_test_smul hv.source _), hu.equation, hv.equation]
  rw [map_add]
  exact h.congr (ae_restrict_of_ae (Lp.coeFn_add _ _).symm)
    (ae_restrict_of_ae (Lp.coeFn_add _ _).symm)

private theorem smul_weak {j : Fin d} {u : H d q 1} {v : L d q}
    (hu : HasWeakDeriv volume ⊤ [axis j] (value u) v) (c : ℝ) :
    HasWeakDeriv volume ⊤ [axis j] (value (c • u)) ⇑(c • v : L d q) := by
  have h : HasWeakDeriv volume ⊤ [axis j] (c • ⇑(value u)) (c • ⇑v) := by
    refine ⟨hu.source.smul c, hu.target.smul c, fun φ => ?_⟩
    simp only [Pi.smul_apply, smul_comm _ c, integral_smul, hu.equation]
  rw [map_smul]
  exact h.congr (ae_restrict_of_ae (Lp.coeFn_smul c _).symm)
    (ae_restrict_of_ae (Lp.coeFn_smul c _).symm)

/-- The weak coordinate derivative from real H¹ to real L². -/
def weakD (j : Fin d) : H d q 1 →L[ℝ] L d q := by
  let D : H d q 1 →ₗ[ℝ] L d q :=
    { toFun := fun u => (component_exists j u).choose
      map_add' := fun u v => component_unique (component_exists j (u+v)).choose_spec.1
        (add_weak (component_exists j u).choose_spec.1 (component_exists j v).choose_spec.1)
      map_smul' := fun c u => component_unique (component_exists j (c • u)).choose_spec.1
        (smul_weak (component_exists j u).choose_spec.1 c) }
  exact D.mkContinuous 1 fun u => by rw [one_mul]; exact (component_exists j u).choose_spec.2

theorem weakD_spec (j : Fin d) (u : H d q 1) :
    HasWeakDeriv volume ⊤ [axis j] (value u) (weakD j u) :=
  (component_exists j u).choose_spec.1

theorem weakD_bound (j : Fin d) (u : H d q 1) : ‖weakD j u‖ ≤ ‖u‖ :=
  (component_exists j u).choose_spec.2

theorem value_core (φ : 𝓢(Eucl d, Eucl q)) :
    (value (Hs.ofRealSchwartz 1 φ) : Eucl d → Eucl q) =ᵐ[volume] φ := by
  rw [value, Hs.realPhysical_ofSchwartz]
  exact φ.coeFn_toLp 2

theorem weakD_core (j : Fin d) (φ : 𝓢(Eucl d, Eucl q)) :
    (weakD j (Hs.ofRealSchwartz 1 φ) : Eucl d → Eucl q) =ᵐ[volume]
      (fun x => fderiv ℝ φ x (axis j)) := by
  have h := (weakD_spec j (Hs.ofRealSchwartz 1 φ)).congr (ae_restrict_of_ae (value_core φ))
    EventuallyEq.rfl
  have hd : ContDiffOn ℝ 1 φ (⊤ : TopologicalSpace.Opens (Eucl d)) :=
    (φ.smooth 1).contDiffOn
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    h.unique (hasWeakDeriv_of_contDiffOn hd (axis j))

end Curvature.Wave
