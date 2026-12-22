import Curvature.Optical.Bootstrap.GraphSource.Product.Basic

/-!
# The lapse multiplier and finite lists in the graph source

The constant bilinear estimate applies componentwise after projection.
The bounded varying lapse is applied to the curvature input, where
continuity follows from dominated convergence.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X time slab tx)
open Sharp.Frame (ListSpace Word)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)

local instance : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1:ℝ≥0∞) ≤ 4/3) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num),one_mul]; norm_num⟩

variable {s K N : ℝ} {D L : ℝ≥0∞} {E V W : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedAddCommGroup W]
    {f g : PlaneEvent → E} {u : PlaneEvent → V} {v : PlaneEvent → W}

theorem Remainder.zero : Remainder s (fun _ => (0:E)) 0 := by
  refine ⟨⟨fun _ => 0,continuous_const,fun _ => Lp.coeFn_zero _ _ _⟩,?_⟩
  simp [tx]

theorem Remainder.sum {ι : Type*} [Fintype ι] {F : ι → PlaneEvent → E} {M : ι → ℝ≥0∞}
    (h : ∀ i, Remainder s (F i) (M i)) :
    Remainder s (fun z => ∑ i, F i z) (∑ i, M i) := by
  classical
  have hh (S : Finset ι) : Remainder s (fun z => ∑ i ∈ S, F i z) (∑ i ∈ S, M i) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (zero (s := s) (E := E))
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact hh _

variable [NormedSpace ℝ E] [NormedSpace ℝ V] [NormedSpace ℝ W]

theorem Remainder.map (h : Remainder s f D) (T : E →L[ℝ] V) :
    Remainder s (fun z => T (f z)) (‖T‖ₑ * D) := by
  obtain ⟨x,hx,hx'⟩ := h.path
  have he (t : Time s) : ⇑(T.compLpL (4/3) volume (x t)) =ᵐ[volume] fun w => T (f (t,w)) :=
    (T.coeFn_compLpL _).trans ((hx' t).fun_comp T)
  refine ⟨⟨_,(T.compLpL (4/3) volume).continuous.comp hx,he⟩,?_⟩
  rw [tx_eq (x := fun t => T.compLpL (4/3) volume (x t)) he,← ofReal_norm]
  refine le_trans ?_ (mul_le_mul_right ((tx_eq hx').symm.trans_le h.bound) _)
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun t =>
    ((T.compLpL (4/3) volume).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (T.norm_compLpL_le) (norm_nonneg _))) _

theorem product_smul (B : V →L[ℝ] W →L[ℝ] E)
    (hu : Quartic s u K) (hv : ClassicalPath (s := s) v)
    (hm : AEStronglyMeasurable v (slab s)) {m : PlaneEvent → ℝ}
    (hmc : ContinuousOn m (Planar.strip s)) (hn : ∀ z ∈ Planar.strip s, ‖m z‖ ≤ N) :
    Remainder s (fun z => m z • B (u z) (v z))
      (‖B‖ₑ * ENNReal.ofReal K * (ENNReal.ofReal N * eLpNorm v 2 (slab s))) := by
  have hh : AEStronglyMeasurable (fun z => m z • v z) (slab s) :=
    (CutTrace.slab_measurable hmc).smul hm
  refine ((product_bound B hu (hv.smul hmc hn) hh).mono (mul_le_mul_right ?_ _)).congr ?_
  · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((RaySup.mem_strip s).mono fun z hz => ?_) _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hn z hz) (norm_nonneg _)
  · intro z _
    exact map_smul (B (u z)) (m z) (v z)

theorem Quartic.entry {q : ℕ} {a : PlaneEvent → ListSpace q} (h : Quartic s a K) (i : Word q) :
    Quartic s (fun z => a z i) K := by
  obtain ⟨x,hx,hx'⟩ := h
  let T : ListSpace q →L[ℝ] ℝ := EuclideanSpace.proj i
  refine ⟨_,(T.compLpL 4 volume).continuous.comp hx,fun t =>
    ⟨(T.coeFn_compLpL _).trans ((hx' t).1.fun_comp T),?_⟩⟩
  refine le_trans ?_ (hx' t).2
  rw [Lp.norm_def,Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae ?_)
  filter_upwards [T.coeFn_compLpL (x t)] with y hy
  rw [Function.comp_apply,hy]
  exact PiLp.norm_apply_le _ _

end Curvature.Optical.Bootstrap.GraphSource
