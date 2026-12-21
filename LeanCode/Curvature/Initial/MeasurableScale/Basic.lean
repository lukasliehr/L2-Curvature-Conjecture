import Curvature.Initial.Continuity.Prefix
import Curvature.Parabolic.Continuation.Weighted.Product
import Curvature.Parabolic.Continuation.Sobolev.Integer
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mixed jets with uniform inverse-square decay

Lemma `st:fm061-1:measurable-scale`. A word consists of spatial
coordinate directions and the time direction. The derivative within
the closed cylinder uses one continuous choice of endpoint jets.
The proof only needs smoothness on that cylinder.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.MeasurableScale
open Parabolic.Graph (Label Plane slice_continuous)
open Parabolic.Continuation (spatialPartial spatialPartial_eq)
open Parabolic.Continuation.Weight (power power_pos one_le)
open Continuity (times box box_unique)
open Sobolev (MultiIndex axis directional)

abbrev Letter := Option (Fin 2)
abbrev Word := List Letter

def direction : Letter → Label
  | none => (1,0)
  | some i => (0,axis i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jet (r : ℝ) (p : Label → E) : Word → Label → E
  | [] => p
  | i :: l => fun z => fderivWithin ℝ (jet r p l) (box r) z (direction i)

def spatial (α : MultiIndex 2) (l : Word) : Word := (Mixed.word α).map some ++ l

def temporal (n : ℕ) (l : Word) : Word := List.replicate n none ++ l

theorem temporal_succ (n : ℕ) (l : Word) :
    temporal (n+1) l = none :: temporal n l := by
  simp only [temporal,List.replicate_succ,List.cons_append]

structure Data (r : ℝ) (p : Label → E) : Prop where
  lower : -2 < r
  upper : r ≤ 2
  smooth : ContDiffOn ℝ ∞ p (box r)
  decay : ∀ l, ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ box r, ‖jet r p l z‖ ≤ A * power (-2) z.2

theorem box_product (r : ℝ) :
    volume.restrict (box r) = (volume.restrict (times r)).prod (volume : Measure Plane) :=
  (Measure.restrict_prod_eq_prod_univ _).symm

theorem box_measurable (r : ℝ) : MeasurableSet (box r) :=
  measurableSet_Icc.prod MeasurableSet.univ

theorem majorant : MemLp (power (-2)) 2 volume :=
  Parabolic.Continuation.Weighted.majorant

namespace Data
variable {r s t : ℝ} {p : Label → E} (h : Data r p)
include h

theorem regular (l : Word) : ContDiffOn ℝ ∞ (jet r p l) (box r) := by
  induction l with
  | nil => exact h.smooth
  | cons i l ih =>
    exact (ih.fderivWithin (box_unique h.lower) (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply
      (contDiffOn_const (c := direction i))

theorem slice_smooth (l : Word) (ht : t ∈ times r) :
    ContDiff ℝ ∞ (fun y => jet r p l (t,y)) :=
  contDiffOn_univ.mp ((h.regular l).comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ⟨ht,trivial⟩))

theorem slice_space (l : Word) (ht : t ∈ times r) (y : Plane) (i : Fin 2) :
    fderiv ℝ (fun x => jet r p l (t,x)) y (axis i) = jet r p (some i :: l) (t,y) := by
  have hd := ((h.regular l).differentiableOn (by simp) (t,y) ⟨ht,trivial⟩).hasFDerivWithinAt
  have hm : MapsTo (fun x => (t,x)) univ (box r) := fun _ _ => ⟨ht,trivial⟩
  have he := hd.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y).hasFDerivWithinAt hm
  exact DFunLike.congr_fun (he.hasFDerivAt univ_mem).fderiv (axis i)

theorem slice_word (l : Word) (ht : t ∈ times r) (v : List (Fin 2)) :
    directional (v.map axis) (fun y => jet r p l (t,y)) =
      fun y => jet r p (v.map some ++ l) (t,y) := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    funext y
    rw [List.map_cons,directional,ih]
    exact h.slice_space _ ht y i

theorem slice_partial (l : Word) (ht : t ∈ times r) (α : MultiIndex 2) :
    spatialPartial α (fun y => jet r p l (t,y)) =
      fun y => jet r p (spatial α l) (t,y) := by
  rw [spatialPartial_eq]
  exact h.slice_word l ht (Mixed.word α)

theorem slice_time (l : Word) (ht : t ∈ times r) (y : Plane) :
    HasDerivWithinAt (fun s => jet r p l (s,y)) (jet r p (none :: l) (t,y)) (times r) t := by
  have hd := ((h.regular l).differentiableOn (by simp) (t,y) ⟨ht,trivial⟩).hasFDerivWithinAt
  have hm : MapsTo (fun s => (s,y)) (times r) (box r) := fun _ hs => ⟨hs,trivial⟩
  exact hd.comp_hasDerivWithinAt t
    (((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt) hm

theorem uniform (l : Word) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ box r, ‖jet r p l z‖ ≤ A := by
  obtain ⟨A,hA,hb⟩ := h.decay l
  exact ⟨A,hA,fun z hz => (hb z hz).trans (mul_le_of_le_one_right hA
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le z.2) (by norm_num)))⟩

theorem square (l : Word) : MemLp (jet r p l) 2 (volume.restrict (box r)) := by
  have hi := majorant.comp_snd (volume.restrict (times r))
  rw [← box_product] at hi
  obtain ⟨A,_,hb⟩ := h.decay l
  refine MemLp.of_le_mul (c := A) hi
    ((h.regular l).continuousOn.aestronglyMeasurable (box_measurable r)) ?_
  filter_upwards [ae_restrict_mem (box_measurable r)] with z hz
  rw [Real.norm_of_nonneg (power_pos _ _).le]
  exact hb z hz

theorem slice_mem (l : Word) (ht : t ∈ times r) :
    MemLp (fun y => jet r p l (t,y)) 2 volume := by
  obtain ⟨A,_,hb⟩ := h.decay l
  refine MemLp.of_le_mul (c := A) majorant (h.slice_smooth l ht).continuous.aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (power_pos _ _).le]
  exact hb (t,y) ⟨ht,trivial⟩

end Data
end Curvature.Initial.MeasurableScale
