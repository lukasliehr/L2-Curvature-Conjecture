import Curvature.Connection.Buffer.Products
import Curvature.Connection.Buffer.Isometry
import Curvature.Einstein.State.Composition.Superposition
import Curvature.Einstein.Reduction
import Curvature.Weighted.Products.Basic

/-!
# Smooth substitution in the bounded jet space

Lemma 39.7. For compactly supported nonlinearities, show smoothness
into each spatial supremum space by induction on the order of the
spatial derivative. Smoothness into the closed subspace follows by
isometry. A common compact range for a whole neighbourhood then
reduces the open-domain assertion to that global construction.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Connection.Buffer.Cb

open Weighted (X Index JetIndex degree)
open Mixed (derivs subindices unitIndex word binomial)
open Sobolev (axis)
open Einstein.Iteration (applyBC)
open Einstein.Iteration.Superposition (post smooth smooth_derivative)

universe u v
variable {r : ℕ} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Jet

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : V → W} {α : Index}

def SmoothSlot (r : ℕ) (P : V → W) (α : Index) : Prop :=
  ∃ D : Cb r V → X →ᵇ W, ContDiff ℝ ∞ D ∧
    ∀ u, ⇑(D u) = derivs axis α (P ∘ field u)

theorem base (hP : ContDiff ℝ ∞ P) (hc : HasCompactSupport P) :
    SmoothSlot r P 0 :=
  ⟨_,(smooth hP hc).comp (read (E := V) (zero r)).contDiff,
    fun _ => by rw [Mixed.derivs_zero]; rfl⟩

private theorem chain (hP : ContDiff ℝ ∞ P) (u : Cb r V) (ha : degree α < r) (i : Fin 3) :
    derivs axis (α + unitIndex i) (P ∘ field u) =
      fun x => ∑ β ∈ subindices α, binomial α β •
        derivs axis β (fderiv ℝ P ∘ field u) x
          (derivs axis (unitIndex i + (α-β)) (field u) x) := by
  have hh : ContDiff ℝ r P := hP.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have he : derivs axis (unitIndex i) (P ∘ field u) =
      fun x => fderiv ℝ P (field u x) (derivs axis (unitIndex i) (field u) x) := by
    funext x
    simp only [Mixed.derivs_axis,Weighted.coordinateDirections_unit,Sobolev.directional]
    rw [fderiv_comp _ (hP.differentiable (by simp) _)
      ((regular u).differentiable (by exact_mod_cast (show r ≠ 0 by omega)) _)]
    rfl
  have hg := Buffer.regular (k := degree α) (α := unitIndex i) (regular u)
    (by rw [Weighted.degree_unit]; exact ha)
  have hd : ContDiff ℝ (degree α) (fderiv ℝ P ∘ field u) :=
    ((smooth_derivative hP).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).comp
      ((regular u).of_le (by exact_mod_cast ha.le))
  rw [add_comm α,← repeated (hh.comp (regular u))
    (show degree (unitIndex i) + degree α ≤ r by rw [Weighted.degree_unit]; omega),he]
  refine (product (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hd hg le_rfl).trans ?_
  funext x
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [repeated (regular u) (show degree (unitIndex i) + degree (α-β) ≤ r by
    rw [Weighted.degree_unit]
    have := right_degree α β
    omega)]
  rfl

theorem inductive_step (hP : ContDiff ℝ ∞ P) (ha : degree α < r) (i : Fin 3)
    (h : ∀ β ∈ subindices α, SmoothSlot r (fderiv ℝ P) β) :
    SmoothSlot r P (α + unitIndex i) := by
  classical
  unfold SmoothSlot at h
  choose! D hd he using h
  have hl (β : Index) : degree (unitIndex i + (α-β)) ≤ r := by
    rw [add_comm,Weighted.degree_step]
    exact (right_degree α β).trans_lt ha
  let j (β : Index) : JetIndex r := ⟨_,Weighted.mem_indices.mpr (hl β)⟩
  let F (β : Index) (u : Cb r V) :=
    binomial α β • applyBC V W (D β u) (read (j β) u)
  have hs (β) (hβ : β ∈ subindices α) : ContDiff ℝ ∞ (F β) :=
    (((applyBC V W).contDiff.comp (hd β hβ)).clm_apply (read (j β)).contDiff).const_smul _
  refine ⟨fun u => ∑ β ∈ subindices α, F β u,ContDiff.sum hs,fun u => ?_⟩
  rw [chain hP u ha i]
  funext x
  rw [BoundedContinuousFunction.sum_apply]
  refine Finset.sum_congr rfl fun β hβ => ?_
  change binomial α β • D β u x (read (j β) u x) = _
  rw [he β hβ,represents]

end Jet

private theorem finite (n : ℕ) {W : Type (max u v)} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : V → W} (hP : ContDiff ℝ ∞ P) (hc : HasCompactSupport P) (α : Index)
    (hn : degree α ≤ n) (hr : degree α ≤ r) : SmoothSlot r P α := by
  induction n generalizing W α with
  | zero =>
    rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero hn)]
    exact base hP hc
  | succ n ih =>
    induction α using Mixed.index_induction with
    | base => exact base hP hc
    | step α i _ =>
      rw [Weighted.degree_step] at hn hr
      exact inductive_step hP hr i fun β hβ =>
        ih (smooth_derivative hP) (hc.fderiv ℝ) β
          ((left_degree hβ).trans (Nat.le_of_succ_le_succ hn)) ((left_degree hβ).trans (Nat.le_of_succ_le hr))

variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : V → W}

theorem all_slots (hP : ContDiff ℝ ∞ P) (hc : HasCompactSupport P)
    (α : Index) (hr : degree α ≤ r) : SmoothSlot r P α := by
  induction α using Mixed.index_induction with
  | base => exact base hP hc
  | step α i _ =>
    rw [Weighted.degree_step] at hr
    exact inductive_step hP hr i fun β hβ =>
      finite (degree α) (smooth_derivative hP) (hc.fderiv ℝ) β (left_degree hβ)
        ((left_degree hβ).trans (Nat.le_of_succ_le hr))

/-- Global substitution on the range of a compactly supported smooth map. -/
theorem compact_substitution [CompleteSpace W] (r : ℕ) (hP : ContDiff ℝ ∞ P)
    (hc : HasCompactSupport P) :
    ∃ S : Cb r V → Cb r W, ContDiff ℝ ∞ S ∧ ∀ u, field (S u) = P ∘ field u := by
  choose D hd he using fun α : JetIndex r => all_slots hP hc α.val
    (Weighted.mem_indices.mp α.property)
  let A (u : Cb r V) : Tuple r (X →ᵇ W) := WithLp.toLp 1 fun α => D α u
  have hm (u : Cb r V) : A u ∈ Cb r W :=
    mem ((hP.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl r)).comp (regular u)) (he · u)
  refine ⟨fun u => ⟨A u,hm u⟩,smooth_lift (Cb r W).subtypeₗᵢ ?_,fun u =>
    (he (zero r) u).trans (Mixed.derivs_zero axis _)⟩
  exact (contDiff_piLp 1).mpr hd

end Curvature.Connection.Buffer.Cb
