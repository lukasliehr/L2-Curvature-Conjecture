import Curvature.Connection.Equations.First
import Curvature.Recovery.Datum.SpatialCartan
import Curvature.Recovery.Order.SpatialEndpoints

/-!
# The normal derivative of the spatial connection on a leaf

Lemma `st:fd175-1:time-cartan`. By the Cartan identity for one normal and one spatial direction,
`TA` is a fixed linear image of `dA₀`, `𝐑` and `𝒜 ⊗ 𝒜` with `𝒜 = (A,A₀)`. The linear terms are
bounded by the recovery of the spatial connection, the quadratic ones by `η (D_m + U)`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Mat Setting)
open Optical.FixedFace (Dominated)

/-! ### The Cartan identity as a linear map -/

/-- The index of the entries of `𝒜 = (A,A₀)`. -/
abbrev FormIndex : Type := (Fin 3 × Fin 4 × Fin 4) ⊕ (Unit × Fin 4 × Fin 4)

/-- `TA` in terms of `dA₀`, `𝐑` and `𝒜 ⊗ 𝒜`. -/
def timeCartanMap : ((Fin 3 × Unit × Fin 4 × Fin 4) ⊕ ((Fin 4 × Fin 4) × Fin 4 × Fin 4) ⊕
    FormIndex × FormIndex → ℝ) →ₗ[ℝ] Fin 3 × Fin 4 × Fin 4 → ℝ where
  toFun v a := v (.inl (a.1,(),a.2)) + v (.inr (.inl ((0,a.1.succ),a.2))) +
    v (.inr (.inr (.inr ((),0,a.1.succ),.inr ((),a.2)))) +
    ∑ l : Fin 3, (v (.inr (.inr (.inr ((),l.succ,a.1.succ),.inl (l,a.2)))) -
      v (.inr (.inr (.inl (a.1,l.succ,0),.inl (l,a.2))))) -
    ∑ k : Fin 4, (v (.inr (.inr (.inr ((),a.2.1,k),.inl (a.1,k,a.2.2)))) -
      v (.inr (.inr (.inl (a.1,a.2.1,k),.inr ((),k,a.2.2)))))
  map_add' v w := funext fun a => by
    simp only [Pi.add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    ring
  map_smul' c v := funext fun a => by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- `𝒜 = (A,A₀)` -/
abbrev formField : M → FormIndex → ℝ := joined (spatialField C) (temporalField C)

/-- The Cartan identity for the normal and the spatial directions. -/
theorem time_connection_projection : time C (spatialField C) = fun p => timeCartanMap
    (joined (grad C (temporalField C)) (joined (curvatureField C)
      (tensorField (formField C) (formField C))) p) := by
  funext p ⟨i,α,β⟩
  have hR (l : Fin 3) : C.R i l p = C.A 0 p l.succ i.succ - C.A i.succ p l.succ 0 :=
    ((C.temporal_structure i p).2 l).symm.trans (C.structure_eq _ _ _ _)
  refine (congrArg (fun U : Mat => U α β) (C.TA i p)).trans ?_
  simp only [hR,← (C.temporal_boost i p).1,Connection.comm,Matrix.add_apply,Matrix.sub_apply,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul,sub_mul,
    ← Finset.sum_sub_distrib]
  rfl

end Slab

/-! ### The rows on the leaves -/

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ}

/-- `𝒜 = (A,A₀)` -/
abbrev forms (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : x.M → FormIndex → ℝ := formField x.C

theorem smooth_forms (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I x.forms :=
  x.smooth_A.joined x.smooth_A₀

theorem forms_row {p : ℝ≥0∞} (hp : 1 ≤ p) {i : ℕ} {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}
    (h₁ : (fun x : SpatialLeaf Λ m => x.jets p i x.A) ≲ G)
    (h₂ : (fun x : SpatialLeaf Λ m => x.jets p i x.A₀) ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets p i x.forms) ≲ G :=
  joined_row (fun x => x.smooth_A) (fun x => x.smooth_A₀) hp h₁ h₂

/-- `D_(m-1) ≤ D_m + U` -/
theorem previous_low (hm : 1 ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q (m - 1)) ≲ lowSize := .of_le fun x => by
  rw [x.Q_of_lt (by omega)]
  exact (x.h.sizeD_mono x.η (Nat.sub_le m 1)).trans le_self_add

theorem forms_low :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 0 x.forms) ≲ fun x => ENNReal.ofReal x.η :=
  forms_row (by norm_num) A_small (.le_of (fun x => (x.jets_zero 6 x.A₀).le) (A₀_low (by simp)))

theorem forms_six (hm : 1 ≤ m) {i : ℕ} (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 i x.forms) ≲ fun x => x.Q i :=
  forms_row (by norm_num) (A_six hi) (temporal_six hm hi)

theorem forms_three {i : ℕ} (h₁ : 1 ≤ i) (hi : i < m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 i x.forms) ≲ fun x => x.Q i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' h₁
  exact forms_row (by norm_num) (A_three hi.le)
    ((A₀_three (by omega)).trans (Q_row (Nat.le_succ i)))

/-- `‖d^m 𝒜‖₃ ≤ C (D_m + U)` -/
theorem forms_top (hm : 1 ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 m x.forms) ≲ lowSize := by
  have h : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 (m - 1 + 1) x.A₀) ≲ lowSize :=
    (A₀_three (by omega)).trans (previous_low hm)
  rw [Nat.sub_add_cancel hm] at h
  exact forms_row (by norm_num) A_top_three h

/-- `‖d^(m+1)A₀‖₂ ≤ C (Z + D_m)` -/
theorem gradient_row (hm : 1 ≤ m) : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.jets 2 (m + 1) x.A₀) ≲ fun x => x.jets 2 (m + 2) x.B' + x.dataSize :=
  (Dominated.le_of (fun x => joined_right 2 (m + 1) x x.E₀ x.A₀)
    (pair_two hm m le_rfl)).trans (small_row hm)

/-- `‖d^m TA‖₂ ≤ C (Z + D_m)` -/
theorem time_connection_row (hm : 1 ≤ m) : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.jets 2 m x.TA) ≲ fun x => x.jets 2 (m + 2) x.B' + x.dataSize := by
  have hf := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_forms
  have h₁ := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_A₀.grad (C := x.C)
  have h₂ := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_R
  have h₃ := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_forms.tensor x.smooth_forms
  have h₄ := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => (h₂ x).joined (h₃ x)
  refine .le_of (fun x => (congrArg (x.jets 2 m) (time_connection_projection x.C)).le)
    ((linear_row (fun x => (h₁ x).joined (h₄ x)) timeCartanMap 2 m).trans
      (joined_row h₁ h₄ (by norm_num) ?_ (joined_row h₂ h₃ (by norm_num) ?_ ?_)))
  · exact .le_of (fun x => (x.jets_grad 2 m x.A₀).le) (gradient_row hm)
  · exact .le_of (fun x => le_add_self) (spatial_row hm)
  · exact (tensor_row hf hf 2 m (quadratic_small hf hf hm forms_low forms_low
      (fun i hi => forms_six hm hi.le) (fun i => forms_three) (forms_top hm) (forms_top hm))).trans
        (small_row hm)

end SpatialLeaf

open SpatialLeaf in
/-- **Lemma** `st:fd175-1:time-cartan`. `‖d^m TA‖₂ ≤ C (Z + D_m)` with `Z = ‖d^(m+2)B‖₂` on every
leaf, with one constant for all data with the fixed parameters. -/
theorem spatial_time_cartan (Λ : SpatialConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval),
      (D.h.over D.K).slice 2 (jet D.C m (time D.C (spatialField D.C))) s ≤
        ENNReal.ofReal c * ((D.h.over D.K).slice 2 (jet D.C (m + 2) (matrices D.B.B)) s +
          D.h.sizeD D.K D.η m) := by
  by_cases hm : 1 ≤ m
  · obtain ⟨c,h₁,hc⟩ := (time_connection_row.{u₁,u₂,u₃,u₄} (Λ := Λ) hm).bound
    exact ⟨c,h₁,fun D s => hc ⟨D,s⟩⟩
  · exact ⟨1,le_rfl,fun D _ => (hm D.datum.order).elim⟩

end Curvature.Recovery
