import Curvature.Wave.EnergyFamily.Bounds

/-!
# Orthonormal coordinates on real L² and Sobolev classes

For `st:fd029-1:energy-family`, a fibre isometry commutes with weak
derivatives and preserves each summand of the real integer-order
Sobolev norm. The coordinate map on the completion has the expected
L² realization and weak coordinate derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.Fibre

open Sobolev

variable {d q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] Eucl q)

def l2 : L2Class d E →L[ℝ] L d q :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume

theorem l2_ae (u : L2Class d E) :
    (l2 e u : Domain d → Eucl q) =ᵐ[volume] fun x => e (u x) :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL u

@[simp] theorem l2_norm (u : L2Class d E) : ‖l2 e u‖ = ‖u‖ := by
  have he : ∀ᵐ x ∂volume, ‖l2 e u x‖ = ‖u x‖ := by
    filter_upwards [l2_ae e u] with x hx
    rw [hx,e.norm_map]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

variable [FiniteDimensional ℝ E]

theorem l2_weak {u v : L2Class d E} {l : List (Domain d)}
    (h : HasWeakDeriv volume ⊤ l u v) : HasWeakDeriv volume ⊤ l (l2 e u) (l2 e v) := by
  letI := FiniteDimensional.complete ℝ E
  exact (h.postcomp e.toContinuousLinearEquiv.toContinuousLinearMap).congr
    (ae_restrict_of_ae (l2_ae e u).symm) (ae_restrict_of_ae (l2_ae e v).symm)

private theorem sobolev_exists (m : ℕ) (u : Hs.realSpace (m:ℝ) d E) :
    ∃ w : H d q (m:ℝ),
      Hs.realPhysical (Nat.cast_nonneg m) w = l2 e (Hs.realPhysical (Nat.cast_nonneg m) u) ∧
        ‖w‖ = ‖u‖ := by
  have hu := (Hs.mem_real_integer_iff m _).mp ⟨u,rfl⟩
  unfold HasL2Partials at hu
  choose! v hv using hu
  have hw (α) (hα : α ∈ indices d m) :
      HasWeakPartial ⊤ α (l2 e (Hs.realPhysical (Nat.cast_nonneg m) u)) (l2 e (v α)) :=
    l2_weak e (hv α hα)
  obtain ⟨w,he⟩ := (Hs.mem_real_integer_iff m _).mpr
    (fun α hα => ⟨l2 e (v α),hw α hα⟩)
  refine ⟨w,he,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [← he] at hw
  rw [Hs.real_integer_norm_sq (g := fun α => l2 e (v α)) hw,
    Hs.real_integer_norm_sq hv]
  simp only [l2_norm]

private theorem h1_exists (u : Hs.realSpace 1 d E) :
    ∃ w : H d q 1, value w = l2 e (Hs.realPhysical zero_le_one u) ∧ ‖w‖ = ‖u‖ := by
  have h (s : ℝ) (hs : 0 ≤ s) (h1 : s = (1:ℕ)) (v : Hs.realSpace s d E) :
      ∃ w : H d q s, Hs.realPhysical hs w = l2 e (Hs.realPhysical hs v) ∧ ‖w‖ = ‖v‖ := by
    subst s
    exact sobolev_exists e 1 v
  exact h 1 zero_le_one Nat.cast_one.symm u

def h1 : Hs.realSpace 1 d E →L[ℝ] H d q 1 :=
  let L : Hs.realSpace 1 d E →ₗ[ℝ] H d q 1 := {
    toFun := fun u => (h1_exists e u).choose
    map_add' := by
      intro u v
      apply Hs.realPhysical_injective zero_le_one
      refine (h1_exists e (u+v)).choose_spec.1.trans ?_
      rw [map_add,map_add,map_add]
      exact congrArg₂ (· + ·) (h1_exists e u).choose_spec.1.symm (h1_exists e v).choose_spec.1.symm
    map_smul' := by
      intro c u
      apply Hs.realPhysical_injective zero_le_one
      refine (h1_exists e (c • u)).choose_spec.1.trans ?_
      rw [map_smul,map_smul,map_smul]
      exact congrArg (c • ·) (h1_exists e u).choose_spec.1.symm }
  L.mkContinuous 1 fun u => by rw [one_mul]; exact (h1_exists e u).choose_spec.2.le

theorem h1_value (u : Hs.realSpace 1 d E) :
    value (h1 e u) = l2 e (Hs.realPhysical zero_le_one u) := (h1_exists e u).choose_spec.1

@[simp] theorem h1_norm (u : Hs.realSpace 1 d E) : ‖h1 e u‖ = ‖u‖ := (h1_exists e u).choose_spec.2

theorem h1_weak {j : Fin d} {u : Hs.realSpace 1 d E} {v : L2Class d E}
    (h : HasWeakDeriv volume ⊤ [axis j] (Hs.realPhysical zero_le_one u) v) :
    weakD j (h1 e u) = l2 e v := by
  have hc := weakD_spec j (h1 e u)
  rw [h1_value] at hc
  apply Lp.ext
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using hc.unique (l2_weak e h)

end Curvature.Wave.Fibre
