import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adapted frames and the observer metric

Part 2, `st:fm010-1:observer-frame` and `st:geometry:observer-def` (1).
Everything here is algebraic on a single tangent space. The distinguished time
index can be any element of the finite index type.
-/

open Module Set

noncomputable section

namespace Curvature.Observer

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : LinearMap.BilinForm ℝ E} {e T w : E}

/-- The observer metric on the full tangent space. -/
def form (g : LinearMap.BilinForm ℝ E) (T : E) : LinearMap.BilinForm ℝ E :=
  g + (2 : ℝ) • (g.flip T).smulRight (g.flip T)

theorem form_apply (g : LinearMap.BilinForm ℝ E) (T u v : E) :
    form g T u v = g u v + 2 * g u T * g v T := by
  change g u v + 2 * (g u T * g v T) = _
  rw [mul_assoc]

theorem form_symm (hs : ∀ u v, g u v = g v u) (T u v : E) :
    form g T u v = form g T v u := by
  rw [form_apply, form_apply, hs u v]
  ring

/-- Reflection through the orthogonal complement of a non-null vector. -/
def reflect (g : LinearMap.BilinForm ℝ E) (w : E) : E →ₗ[ℝ] E :=
  LinearMap.id - (2 / g w w) • (g w).smulRight w

theorem reflect_apply (g : LinearMap.BilinForm ℝ E) (w u : E) :
    reflect g w u = u - (2 / g w w * g w u) • w := by
  change u - (2 / g w w) • g w u • w = _
  rw [smul_smul]

theorem reflect_involutive (hw : g w w ≠ 0) : Function.Involutive (reflect g w) := by
  intro u
  have hw' : g w (reflect g w u) = -g w u := by
    rw [reflect_apply, map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  rw [reflect_apply, hw', reflect_apply, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem reflect_isometry (hs : ∀ u v, g u v = g v u) (hw : g w w ≠ 0) (u v : E) :
    g (reflect g w u) (reflect g w v) = g u v := by
  rw [reflect_apply g w v, map_sub, map_smul, hs (reflect g w u) v, hs (reflect g w u) w,
    reflect_apply, map_sub, map_smul, map_sub, map_smul, hs v u, hs v w]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem swap_of_nonneg (hs : ∀ u v, g u v = g v u)
    (he : g e e = -1) (hT : g T T = -1) (h : 0 ≤ g e T) :
    ∃ P : E ≃ₗ[ℝ] E, P e = T ∧ ∀ u v, g (P u) (P v) = g u v := by
  let w := e - T
  have hw : g w w = 2 * g w e := by
    rw [show w = e - T from rfl, map_sub (g (e - T)), hs (e - T) e, hs (e - T) T,
      map_sub, map_sub, he, hT, hs T e]
    ring
  have hn : g w w ≠ 0 := by
    rw [hw]
    rw [hs w e, show w = e - T from rfl, map_sub, he]
    linarith
  refine ⟨LinearEquiv.ofInvolutive (reflect g w) (reflect_involutive hn), ?_,
    reflect_isometry hs hn⟩
  change reflect g w e = T
  rw [reflect_apply, div_mul_eq_mul_div, ← hw, div_self hn, one_smul]
  exact sub_sub_cancel e T

/-- Any two unit timelike vectors are related by a linear isometry. The sign choice
also handles equal or opposite inputs. -/
theorem exists_isometry (hs : ∀ u v, g u v = g v u)
    (he : g e e = -1) (hT : g T T = -1) :
    ∃ P : E ≃ₗ[ℝ] E, P e = T ∧ ∀ u v, g (P u) (P v) = g u v := by
  rcases le_total 0 (g e T) with h | h
  · exact swap_of_nonneg hs he hT h
  have he' : g (-e) (-e) = -1 := by simp [he]
  obtain ⟨P, hP, hQ⟩ := swap_of_nonneg hs he' hT (by simpa using h)
  refine ⟨(LinearEquiv.neg ℝ).trans P, hP, ?_⟩
  intro u v
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hQ]
  simp

variable {ι : Type*} [DecidableEq ι] {b : Basis ι ℝ E} {t : ι}

/-- A Lorentz-orthonormal basis with negative direction at index `t`. -/
def LorentzFrame (g : LinearMap.BilinForm ℝ E) (b : Basis ι ℝ E) (t : ι) : Prop :=
  ∀ i j, g (b i) (b j) = if i = j then (if i = t then -1 else 1) else 0

/-- An orthonormal basis for a positive form in ordinary algebraic notation. -/
def OrthoFrame (h : LinearMap.BilinForm ℝ E) (b : Basis ι ℝ E) : Prop :=
  ∀ i j, h (b i) (b j) = if i = j then 1 else 0

/-- Adapt a given Lorentz frame to any prescribed unit timelike first vector. -/
theorem LorentzFrame.adapt (hb : LorentzFrame g b t)
    (hs : ∀ u v, g u v = g v u) (hT : g T T = -1) :
    ∃ c : Basis ι ℝ E, c t = T ∧ LorentzFrame g c t := by
  obtain ⟨P, hP, hQ⟩ := exists_isometry hs (by simpa using hb t t : g (b t) (b t) = -1) hT
  exact ⟨b.map P, hP, fun i j => (hQ (b i) (b j)).trans (hb i j)⟩

/-- The same adapted basis is orthonormal for the positive observer form. -/
theorem LorentzFrame.ortho (hb : LorentzFrame g b t) :
    OrthoFrame (form g (b t)) b := by
  intro i j
  rw [form_apply, hb, hb, hb]
  by_cases hi : i = t
  · subst i
    by_cases hj : j = t
    · subst j
      norm_num
    · simp [hj, Ne.symm hj]
  · simp [hi]

variable [Fintype ι]

theorem OrthoFrame.coord (hb : OrthoFrame g b) (v : E) (i : ι) :
    g v (b i) = b.repr v i := by
  change g.flip (b i) v = _
  conv_lhs => rw [← b.sum_repr v]
  have h (j : ι) : g.flip (b i) (b j) = if j = i then 1 else 0 := hb j i
  simp only [map_sum, map_smul, smul_eq_mul, h, mul_ite, mul_one, mul_zero,
    Fintype.sum_ite_eq']

/-- In an orthonormal basis the squared norm is the sum of squared coordinates. -/
theorem OrthoFrame.squared (hb : OrthoFrame g b) (v : E) :
    g v v = ∑ i, (b.repr v i) ^ 2 := by
  calc
    g v v = g v (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, hb.coord, sq]

theorem OrthoFrame.pos (hb : OrthoFrame g b) {v : E} (hv : v ≠ 0) : 0 < g v v := by
  rw [hb.squared]
  have h : ∃ i, b.repr v i ≠ 0 := by
    by_contra! h
    apply hv
    exact b.ext_elem_iff.mpr (fun i => by simp [h i])
  obtain ⟨i, hi⟩ := h
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

/-- The remaining vectors of the adapted basis span exactly the orthogonal
complement. Their linear independence follows by restriction of the basis. -/
theorem LorentzFrame.spatial_span (hb : LorentzFrame g b t) :
    Submodule.span ℝ (b '' {i | i ≠ t}) = LinearMap.ker (g.flip (b t)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change g (b i) (b t) = 0
    rw [hb, if_neg hi]
  · intro v hv
    have hv' : g v (b t) = 0 := hv
    have ht : b.repr v t = 0 := by
      rw [← hb.ortho.coord, form_apply, hv']
      ring
    rw [← b.sum_repr v]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i = t
    · simp [hi, ht]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- Positivity of the observer form on the entire tangent space. -/
theorem LorentzFrame.observer_pos (hb : LorentzFrame g b t)
    (hs : ∀ u v, g u v = g v u) (hT : g T T = -1) {v : E} (hv : v ≠ 0) :
    0 < form g T v v := by
  obtain ⟨c, rfl, hc⟩ := hb.adapt hs hT
  exact hc.ortho.pos hv

end Curvature.Observer
