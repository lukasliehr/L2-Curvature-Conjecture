import Curvature.Geometry.Optical.Screen
import Curvature.Geometry.Bochner.Norm

/-!
# Restriction and extension of screen forms

A screen form is a genuine covariant tensor on the orthogonal subspace.
Pulling all arguments back by the projection realizes its extension as a
spacetime tensor. This implements the contraction convention in
st:geometry:optical-def at every rank.
-/

open Module Set
noncomputable section

namespace Curvature.Optical
open Tensor

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {q : ℕ}

/-- Evaluation on vector slots only, with the empty tuple allowed. -/
abbrev value (F : Tensor V 0 q) (X : Fin q → V) : ℝ := evaluate Fin.elim0 X F

theorem ext {F G : Tensor V 0 q} (h : ∀ X, value F X = value G X) : F = G := by
  apply (covariantEquiv V q).injective
  ext X
  rw [covariant_apply _ Fin.elim0, covariant_apply _ Fin.elim0]
  exact h X

def pull (L : W →ₗ[ℝ] V) (q : ℕ) : Tensor V 0 q →ₗ[ℝ] Tensor W 0 q :=
  (covariantEquiv W q).symm.toLinearMap ∘ₗ
    MultilinearMap.compLinearMapₗ (fun _ : Fin q => L) ∘ₗ
    (covariantEquiv V q).toLinearMap

theorem value_pull (L : W →ₗ[ℝ] V) (F : Tensor V 0 q) (X : Fin q → W) :
    value (pull L q F) X = value F (L ∘ X) := by
  unfold value
  rw [← covariant_apply, ← covariant_apply]
  change covariantEquiv W q ((covariantEquiv W q).symm _) _ = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem pull_elementary (L : W →ₗ[ℝ] V) (v : Fin 0 → V) (a : Fin q → Dual ℝ V) :
    pull L q (elementary v a) = elementary Fin.elim0 (fun i => (a i).comp L) := by
  apply ext
  intro X
  rw [value_pull]
  simp [value]

theorem value_insert (F : Tensor V 0 (q+1)) (v : V) (X : Fin q → V) :
    value (Tensor.insert 0 v F) X = value F (Fin.cons v X) := by
  induction F using Tensor.induction (finBasis ℝ V) with
  | zero => simp [value]
  | add a b ha hb => simp only [value, map_add] at *; rw [ha,hb]
  | smul c a ha => simp only [value, map_smul] at *; rw [ha]
  | elem u a =>
    simp [value, insert_elementary, Fin.prod_univ_succ]

theorem value_scalar (F : Tensor V 0 0) (X : Fin 0 → V) :
    value F X = scalarEquiv V F :=
  (scalarEquiv_apply F _ _).symm

theorem value_bilinear (B : LinearMap.BilinForm ℝ V) (X : Fin 2 → V) :
    value (ofBilinear B) X = B (X 0) (X 1) := ofBilinear_apply B _ X

theorem value_update_sub (F : Tensor V 0 q) (X : Fin q → V) (i : Fin q) (u v : V) :
    value F (Function.update X i (u-v)) =
      value F (Function.update X i u) - value F (Function.update X i v) := by
  unfold value
  simp only [← covariant_apply]
  exact (covariantEquiv V q F).map_update_sub _ _ _ _

namespace Screen

variable (s : Screen V)

def restrict (q : ℕ) := pull s.plane.subtype q

def projectForm (q : ℕ) := pull s.proj q

theorem value_restrict (F : Tensor V 0 q) (X : Fin q → s.plane) :
    value (s.restrict q F) X = value F (fun i => X i) := value_pull _ _ _

theorem value_projectForm (F : Tensor V 0 q) (X : Fin q → V) :
    value (s.projectForm q F) X = value F (s.proj ∘ X) := value_pull _ _ _

theorem restrict_projectForm (F : Tensor V 0 q) : s.restrict q (s.projectForm q F) = s.restrict q F := by
  apply ext
  intro X
  rw [value_restrict, value_restrict, value_projectForm]
  exact congrArg (value F) (funext fun i => s.proj_eq (X i).property)

theorem projectForm_scalar (F : Tensor V 0 0) : s.projectForm 0 F = F := by
  apply ext
  intro X
  rw [value_projectForm]
  exact congrArg (value F) (Subsingleton.elim _ _)

namespace Valid

variable {s} (h : s.Valid)

def extend (q : ℕ) := pull h.project q

theorem value_extend (F : Tensor s.plane 0 q) (X : Fin q → V) :
    value (h.extend q F) X = value F (h.project ∘ X) := value_pull _ _ _

theorem restrict_extend (F : Tensor s.plane 0 q) : s.restrict q (h.extend q F) = F := by
  apply ext
  intro X
  rw [value_restrict, value_extend]
  exact congrArg (value F) (funext fun i => h.project_subtype (X i))

theorem extend_restrict (F : Tensor V 0 q) :
    h.extend q (s.restrict q F) = s.projectForm q F := by
  apply ext
  intro X
  rw [value_extend, value_restrict, value_projectForm]
  rfl

include h in
theorem projectForm_projectForm (F : Tensor V 0 q) :
    s.projectForm q (s.projectForm q F) = s.projectForm q F := by
  rw [← h.extend_restrict, restrict_projectForm, h.extend_restrict]

/-- Every inverse-metric factor on the projected extensions acts by
the inverse of the actual positive screen metric. -/
theorem metricPair_extend (F G : Tensor s.plane 0 q) :
    metricPair s.flat 0 q (h.extend q F) (h.extend q G) = metricPair h.screenFlat 0 q F G := by
  have H (a : Dual ℝ s.plane) :
      h.project (s.flat.symm (a.comp h.project)) = h.screenFlat.symm a := by
    rw [← h.sharp]
    exact congrArg h.screenFlat.symm (LinearMap.ext fun x => congrArg a (h.project_subtype x))
  induction F using Tensor.induction (finBasis ℝ s.plane) with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | elem v a =>
    induction G using Tensor.induction (finBasis ℝ s.plane) with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | smul c d hd => simp only [map_smul, hd]
    | elem w b =>
      simp only [extend, pull_elementary, metricPair_elementary,
        LinearMap.comp_apply, H, Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty]

theorem metricPair_restrict (F G : Tensor V 0 q) :
    metricPair s.flat 0 q (s.projectForm q F) (s.projectForm q G) =
      metricPair h.screenFlat 0 q (s.restrict q F) (s.restrict q G) := by
  rw [← h.extend_restrict, ← h.extend_restrict G, h.metricPair_extend]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ s.plane}
    (hb : Observer.OrthoFrame s.gamma b)

include hb h in
theorem pair_ortho (F G : Tensor V 0 q) :
    metricPair s.flat 0 q (s.projectForm q F) (s.projectForm q G) =
      ∑ I : Fin q → ι, value F (fun i => b (I i)) * value G (fun i => b (I i)) := by
  rw [h.metricPair_restrict, metricPair_ortho (b := b) (L := h.screenFlat)
    (fun i j => hb i j), Fintype.sum_prod_type, Fintype.sum_subsingleton _ Fin.elim0]
  refine Finset.sum_congr rfl fun I _ => ?_
  have he (A : Tensor V 0 q) : components b 0 q (s.restrict q A) (Fin.elim0, I) =
      value A (fun i => b (I i)) := by
    rw [components_eq_evaluate, Subsingleton.elim (b.dualBasis ∘ Fin.elim0) Fin.elim0]
    exact s.value_restrict A _
  rw [he, he]

end Valid
end Screen
end Curvature.Optical
