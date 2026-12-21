import Curvature.Geometry.Optical.Forms

/-!
# Bilinear forms on the screen

For st:geometry:optical-def, compute the trace, square and squared norm in
every orthonormal screen basis. No symmetry of the two-form is assumed.
-/

open Module Set
noncomputable section

namespace Curvature.Optical
open Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- View the two slots separately. -/
def bilinear (F : Tensor V 0 2) : LinearMap.BilinForm ℝ V :=
  (MultilinearMap.ofSubsingletonₗ ℝ ℝ V ℝ (0 : Fin 1)).symm.toLinearMap.comp
    (covariantEquiv V 2 F).curryLeft

theorem bilinear_apply (F : Tensor V 0 2) (u v : V) :
    bilinear F u v = value F ![u,v] := by
  unfold value
  rw [← covariant_apply]
  change covariantEquiv V 2 F (Fin.cons u (fun _ : Fin 1 => v)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem value_two (F : Tensor V 0 2) (X : Fin 2 → V) :
    value F X = bilinear F (X 0) (X 1) := by
  rw [bilinear_apply]
  exact congrArg (value F) (by funext i; fin_cases i <;> rfl)

theorem bilinear_ofBilinear (B : LinearMap.BilinForm ℝ V) (x y : V) :
    bilinear (ofBilinear B) x y = B x y := by
  rw [bilinear_apply, value_bilinear]
  rfl

namespace Screen

variable (s : Screen V)

def metric : Tensor V 0 2 := s.projectForm 2 (ofBilinear s.flat.toLinearMap)

theorem metric_apply (x y : V) :
    bilinear s.metric x y = s.flat (s.proj x) (s.proj y) := by
  rw [metric, bilinear_apply, value_projectForm, value_bilinear]
  rfl

def trace (F : Tensor V 0 2) : ℝ := metricPair s.flat 0 2 (s.projectForm 2 F) s.metric

/-- On the screen the coefficient is the reciprocal of its dimension. -/
def traceFree (F : Tensor V 0 2) : Tensor V 0 2 :=
  s.projectForm 2 F - ((finrank ℝ V - 2 : ℕ) : ℝ)⁻¹ • (s.trace F • s.metric)

def sharpLeft (F : Tensor V 0 2) : V →ₗ[ℝ] V :=
  s.proj ∘ₗ s.flat.symm.toLinearMap ∘ₗ bilinear F

theorem sharpLeft_apply (F : Tensor V 0 2) (x : V) :
    s.sharpLeft F x = s.proj (s.flat.symm (bilinear F x)) := rfl

theorem sharpLeft_pair (F : Tensor V 0 2) (x : V) (y : s.plane) :
    s.flat (s.sharpLeft F x) y = bilinear F x y := by
  rw [sharpLeft_apply, proj_pair, LinearEquiv.apply_symm_apply]

/-- Both free arguments are projected as well. -/
def square (F : Tensor V 0 2) : Tensor V 0 2 :=
  s.projectForm 2 (ofBilinear (LinearMap.comp (bilinear F) (s.sharpLeft F)))

theorem square_apply (F : Tensor V 0 2) (x y : V) :
    bilinear (s.square F) x y = bilinear F (s.sharpLeft F (s.proj x)) (s.proj y) := by
  rw [square, bilinear_apply, value_projectForm, value_bilinear]
  rfl

variable {s} {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ s.plane}

namespace Valid
variable (h : s.Valid) (hb : Observer.OrthoFrame s.gamma b)
include h

theorem sharpLeft_mem (F : Tensor V 0 2) (x : V) : s.sharpLeft F x ∈ s.plane :=
  h.proj_mem _

include hb

theorem sharpLeft_sum (F : Tensor V 0 2) (x : V) :
    s.sharpLeft F x = ∑ i, bilinear F x (b i) • (b i : V) := by
  let v : s.plane := ⟨_, h.sharpLeft_mem F x⟩
  have he (i : ι) : b.repr v i = bilinear F x (b i) :=
    (hb.coord v i).symm.trans (s.sharpLeft_pair F x (b i))
  have hs := congrArg s.plane.subtype (b.sum_repr v)
  simp only [map_sum, map_smul, he] at hs
  exact hs.symm

theorem square_sum (F : Tensor V 0 2) (x y : s.plane) :
    bilinear (s.square F) x y = ∑ i, bilinear F x (b i) * bilinear F (b i) y := by
  rw [square_apply, s.proj_eq x.property, s.proj_eq y.property, h.sharpLeft_sum hb]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem pair_two (F G : Tensor V 0 2) :
    metricPair s.flat 0 2 (s.projectForm 2 F) (s.projectForm 2 G) =
      ∑ i, ∑ j, bilinear F (b i) (b j) * bilinear G (b i) (b j) := by
  rw [h.metricPair_restrict, metricPair_ortho (b := b) (L := h.screenFlat)
    (fun i j => hb i j), Bochner.sum_rank_two]
  have he (A : Tensor V 0 2) (i j : ι) :
      components b 0 2 (s.restrict 2 A) (Fin.elim0, ![i,j]) = bilinear A (b i) (b j) := by
    rw [components_eq_evaluate, Subsingleton.elim (b.dualBasis ∘ Fin.elim0) Fin.elim0]
    change value (s.restrict 2 A) _ = _
    rw [s.value_restrict, value_two]
    rfl
  simp only [he]

theorem normSq_sum (F : Tensor V 0 2) :
    metricPair s.flat 0 2 (s.projectForm 2 F) (s.projectForm 2 F) =
      ∑ i, ∑ j, (bilinear F (b i) (b j)) ^ 2 := by
  simp only [h.pair_two hb, sq]

theorem trace_sum (F : Tensor V 0 2) :
    s.trace F = ∑ i, bilinear F (b i) (b i) := by
  have he (i j : ι) : bilinear (ofBilinear s.flat.toLinearMap) (b i) (b j) =
      if i = j then 1 else 0 := (bilinear_ofBilinear _ _ _).trans (hb i j)
  simp only [trace, metric, h.pair_two hb, he, mul_ite, mul_one, mul_zero,
    Fintype.sum_ite_eq]

omit hb in
theorem traceFree_trace (F : Tensor V 0 2) : s.trace (s.traceFree F) = 0 := by
  obtain ⟨e,he⟩ := h.ortho
  rw [h.trace_sum he]
  have H (i) : bilinear (s.traceFree F) (e i) (e i) =
      bilinear F (e i) (e i) - ((finrank ℝ V - 2 : ℕ) : ℝ)⁻¹ * s.trace F := by
    have hu : bilinear s.metric (e i) (e i) = 1 := by
      rw [metric_apply, proj_eq _ (e i).property]
      exact (he i i).trans (if_pos rfl)
    rw [traceFree, bilinear_apply]
    unfold value
    rw [map_sub, map_smul, map_smul]
    change value (s.projectForm 2 F) _ - _ • _ • value s.metric _ = _
    rw [s.value_projectForm, value_two, value_two s.metric]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      s.proj_eq (e i).property, hu, smul_eq_mul, mul_one]
  simp only [H, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, ← h.trace_sum he]
  by_cases hn : finrank ℝ V - 2 = 0
  · have hh : s.trace F = 0 := by
      rw [h.trace_sum he]
      exact Finset.sum_eq_zero fun i _ => (Nat.not_lt_zero i.val (hn ▸ i.isLt)).elim
    simp [hh]
  · have hn' : ((finrank ℝ V - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul, sub_self]

end Valid
end Screen
end Curvature.Optical
