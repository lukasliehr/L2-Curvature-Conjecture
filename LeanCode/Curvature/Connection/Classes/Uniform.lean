import Curvature.Connection.Classes.Model
import Curvature.Connection.Classes.Splits

/-!
# Elliptic equations for the differentiated temporal connection

Proposition `st:connection:TA0`. The equations for the universal vacuum
Coulomb frame give source lists. Projection carries these lists to every
frame, in particular to the smooth functions of every vacuum Coulomb setting.
The constant is one plus the sum of the coefficient suprema of all lists.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology LaurentPolynomial
noncomputable section

namespace Curvature.Connection

universe u v w

open Family FrameAlgebra

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The elliptic equation for a function with its flux and source given by
the evaluations of four lists. -/
structure DivergenceForm (f : M → ℝ) (G : SourceList F₁) (G₂ : Fin 3 → SourceList F₂) : Prop where
  smooth : SmoothScalar I (C.eval G)
  smooth_flux (l : Fin 3) : SmoothScalar I (C.eval (G₂ l))
  mem : C.eval G ∈ C.cls C.laurent F₁
  mem_flux (l : Fin 3) : C.eval (G₂ l) ∈ C.cls C.laurent F₂
  equation (p : M) : C.lap f p = ∑ l, C.d (C.eval (G₂ l)) p l + C.eval G p

/-- The frame of a vacuum Coulomb setting. -/
def model (hv : C.metric.Vacuum) (hc : C.Coulomb) : Model where
  carrier := smoothAlgebra I M
  frame := C.algebra
  vacuum := C.algebra_vacuum hv
  coulomb := C.algebra_coulomb hc

theorem divergenceForm_of {f : smoothAlgebra I M} {G : SourceList F₁}
    {G₂ : Fin 3 → SourceList F₂}
    (h : C.algebra.lap f = ∑ l, C.algebra.d l (C.algebra.eval (G₂ l)) + C.algebra.eval G) :
    C.DivergenceForm f.1 G G₂ where
  smooth := C.smooth_eval G
  smooth_flux l := C.smooth_eval (G₂ l)
  mem := C.eval_mem G
  mem_flux l := C.eval_mem (G₂ l)
  equation p := by
    have h := congrArg (ev I p) h
    rw [C.ev_lap, map_add, map_sum, C.ev_eval] at h
    refine h.trans (congrArg (· + _) (Finset.sum_congr rfl fun l _ => ?_))
    rw [C.ev_d, C.eval_eq]

end Setting

/-- Lists for the universal frame. -/
theorem exists_lists : ∃ (G : Fin 3 → Fin 3 → SourceList F₁)
    (G₂ : Fin 3 → Fin 3 → Fin 3 → SourceList F₂) (N : Fin 3 → SourceList F₁)
    (N₂ : Fin 3 → Fin 3 → SourceList F₂), ∀ m : Model.{u},
      (∀ j i, m.frame.lap (m.frame.T (m.frame.q j i)) =
        ∑ l, m.frame.d l (m.frame.eval (G₂ j i l)) + m.frame.eval (G j i)) ∧
      ∀ i, m.frame.lap (m.frame.d i (m.frame.T m.frame.n)) =
        ∑ l, m.frame.d l (m.frame.eval (N₂ i l)) + m.frame.eval (N i) := by
  have hv := universal_vacuum.{u}
  have hc := universal_coulomb.{u}
  choose G hG using fun j i => universal.{u}.exists_list (sourceQ_mem hv hc j i)
  choose G₂ hG₂ using fun j i l => universal.{u}.exists_list (fluxQ_mem hv hc j i l)
  choose N hN using fun i => universal.{u}.exists_list (universal.{u}.H_S_mem i)
  choose N₂ hN₂ using fun i l => universal.{u}.exists_list (fluxN_mem (E := universal.{u}) i l)
  refine ⟨G, G₂, N, N₂, fun m => ⟨fun j i => ?_, fun i => ?_⟩⟩
  · have h := congrArg m.proj.map (hv.lap_T_q hc j i)
    simp only [← hG, ← hG₂, map_add, map_sum, Hom.lap, Hom.T, Hom.d, Hom.eval] at h
    exact (congrArg (fun x => m.frame.lap (m.frame.T x)) (m.proj.A 0 j.succ i.succ)).symm.trans h
  · have h := congrArg m.proj.map (hv.lap_d_T_n i)
    simp only [← hN, ← hN₂, map_add, map_sum, Hom.lap, Hom.T, Hom.d, Hom.eval, m.proj.n] at h
    exact h

/-- Elliptic equations for `T q` and `d (T n)`. The lists and the constant
are fixed before the setting. -/
theorem temporal_equations : ∃ (C₀ : ℝ) (G : Fin 3 → Fin 3 → SourceList F₁)
    (G₂ : Fin 3 → Fin 3 → Fin 3 → SourceList F₂) (N : Fin 3 → SourceList F₁)
    (N₂ : Fin 3 → Fin 3 → SourceList F₂), 1 ≤ C₀ ∧
    ((∀ j i, weight (G j i) ≤ C₀) ∧ (∀ j i l, weight (G₂ j i l) ≤ C₀) ∧
      (∀ m, weight (N m) ≤ C₀) ∧ ∀ m l, weight (N₂ m l) ≤ C₀) ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t), C.metric.Vacuum → C.Coulomb →
      (∀ j i, C.DivergenceForm (C.T fun p => C.q p j i) (G j i) (G₂ j i)) ∧
      (∀ m, C.DivergenceForm (fun p => C.d (C.T (Curvature.lapse I g t)) p m) (N m) (N₂ m)) ∧
      C.cls C.laurent ((space + accel) * Family.lapse.d) ≤ C.cls C.laurent F₁ := by
  obtain ⟨G, G₂, N, N₂, h⟩ := exists_lists.{u}
  have hG j i := weight_nonneg (G j i)
  have hG₂ j i l := weight_nonneg (G₂ j i l)
  have hN m := weight_nonneg (N m)
  have hN₂ m l := weight_nonneg (N₂ m l)
  have h₁ : 0 ≤ ∑ j, ∑ i, weight (G j i) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hG j i
  have h₂ : 0 ≤ ∑ j, ∑ i, ∑ l, weight (G₂ j i l) := Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hG₂ j i l
  have h₃ : 0 ≤ ∑ m, weight (N m) := Finset.sum_nonneg fun m _ => hN m
  have h₄ : 0 ≤ ∑ m, ∑ l, weight (N₂ m l) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun l _ => hN₂ m l
  refine ⟨1 + (∑ j, ∑ i, weight (G j i)) + (∑ j, ∑ i, ∑ l, weight (G₂ j i l)) +
    (∑ m, weight (N m)) + ∑ m, ∑ l, weight (N₂ m l), G, G₂, N, N₂, by linarith,
    ⟨fun j i => ?_, fun j i l => ?_, fun m => ?_, fun m l => ?_⟩, ?_⟩
  · have h := (Finset.single_le_sum (fun i _ => hG j i) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, weight (G j i))
        (fun j _ => Finset.sum_nonneg fun i _ => hG j i) (Finset.mem_univ j))
    linarith
  · have h := ((Finset.single_le_sum (fun l _ => hG₂ j i l) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun i => ∑ l, weight (G₂ j i l))
        (fun i _ => Finset.sum_nonneg fun l _ => hG₂ j i l) (Finset.mem_univ i))).trans
      (Finset.single_le_sum (f := fun j => ∑ i, ∑ l, weight (G₂ j i l))
        (fun j _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hG₂ j i l)
        (Finset.mem_univ j))
    linarith
  · have h := Finset.single_le_sum (fun m _ => hN m) (Finset.mem_univ m)
    linarith
  · have h := (Finset.single_le_sum (fun l _ => hN₂ m l) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun m => ∑ l, weight (N₂ m l))
        (fun m _ => Finset.sum_nonneg fun l _ => hN₂ m l) (Finset.mem_univ m))
    linarith
  · intro E H M _ _ _ _ _ _ I _ g t C hv hc
    have hm := h (C.model hv hc)
    exact ⟨fun j i => C.divergenceForm_of (hm.1 j i), fun m => C.divergenceForm_of (hm.2 m),
      C.lapse_second⟩

end Curvature.Connection
