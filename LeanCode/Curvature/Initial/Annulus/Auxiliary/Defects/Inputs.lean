import Curvature.Initial.Annulus.Auxiliary.Defects.Bounds
import Curvature.Parabolic.Graph.CoefficientMap.Words

/-!
# Cartesian input entries and inverse derivatives

Recover the ordered partials of the metric perturbation and
tensor from the common annular size. Each inverse derivative
is a contraction of two lower-order inverse jets with a
positive-order metric jet.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Defects

open Parabolic.Graph (Field Ambient)
open Parabolic
open Extension.Radial (partial₁)
open Sobolev (axis directional indices multiplicity)
open Weighted (JetIndex)
open RicciCoordinates (coord form)

variable {L : ℝ} {a : Sample L → ℝ} {f : Family L} {n : ℕ}

theorem order_transfer (hf : ∀ D, ContDiff ℝ ∞ (f D))
    (h : ∀ l : List (Fin 3), l.length ≤ n → Value a (fun D => directional (l.map axis) (f D))) :
    Bounds a f n := by
  induction n generalizing f with
  | zero => exact h [] le_rfl
  | succ n ih =>
    refine ⟨h [] (by simp),fun i => ih
      (fun D => ((hf D).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const) ?_⟩
    intro l hl
    have he : (fun D => directional (l.map axis) (diff i f D)) =
        fun D => directional ((l ++ [i]).map axis) (f D) := by
      funext D
      clear hl
      induction l with
      | nil => rfl
      | cons j l hh => simp only [List.cons_append,List.map_cons,directional,hh]
    rw [he]
    exact h _ (by simpa using hl)

theorem word_bound {F : Field} (hf : ContDiff ℝ ∞ F) (l : List (Fin 3))
    (hl : l.length ≤ 3) {x : Ambient} (hx : x ∈ shell) :
    ‖directional (l.map axis) F x‖ₑ ≤ cNorm shell 3 F := by
  have hn : multiplicity l ∈ indices 3 3 := by
    have he := (Sobolev.coordinateDirections_perm l).length_eq
    rw [List.length_map,Sobolev.coordinateDirections_length] at he
    exact Sobolev.mem_indices.mpr (he.symm.trans_le hl)
  let α : JetIndex 3 := ⟨_,hn⟩
  rw [Graph.Coefficient.mixed_direction hf, Mixed.derivs_axis]
  exact (le_iSup₂_of_le x hx (le_refl _)).trans (Finset.single_le_sum
    (f := fun a : JetIndex 3 => ⨆ z ∈ shell, ‖Extension.Classical.classicalPartial a.val F z‖ₑ)
    (fun _ _ => bot_le) (Finset.mem_univ α))

theorem input (hL : 1 ≤ L) (F : Sample L → Field) (hf : ∀ D, ContDiff ℝ ∞ (F D))
    (hn : ∀ D, cNorm shell 3 (F D) ≤ ENNReal.ofReal (L * D.ε)) (i j : Fin 3) :
    Small (fun D x => F D x i j) 3 := by
  refine order_transfer (fun D => (coord i j).contDiff.comp (hf D)) fun l hl => ?_
  refine ⟨fun D => Graph.Coefficient.directional_smooth
    ((coord i j).contDiff.comp (hf D)) _,L,zero_le_one.trans hL,fun D x hx => ?_⟩
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((word_bound (hf D) l hl hx).trans (hn D))
  rw [ENNReal.toReal_ofReal (mul_nonneg (zero_le_one.trans hL) D.pos),toReal_enorm] at he
  change |directional (l.map axis) (coord i j ∘ F D) x| ≤ _
  have hh : directional (l.map axis) (coord i j ∘ F D) x =
      coord i j (directional (l.map axis) (F D) x) :=
    congrFun (Graph.Coefficient.directional_post (coord i j) (hf D) (l.map axis)) x
  rw [hh]
  have hb (A : RicciCoordinates.Mat 3) : |A i j| ≤ ‖A‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,frobenius_norm_sq]
    exact (Finset.single_le_sum (f := fun b => (A i b)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (A a b)^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact (hb _).trans he

theorem tensor (hL : 1 ≤ L) (i j : Fin 3) :
    Small (fun D : Sample L => fun x => D.k x i j) 3 :=
  input hL Sample.k (fun D => D.h.tensor) (fun D => le_add_self.trans D.norm) i j

theorem metric_diff (hL : 1 ≤ L) (a i j : Fin 3) :
    Small (fun D : Sample L => partial₁ a (fun x => D.g x i j)) 2 := by
  have hh := (input hL (fun D x => D.g x - 1) (fun D => D.h.metric.sub contDiff_const)
    (fun D => le_self_add.trans D.norm) i j).deriv a
  have he : diff a (fun D : Sample L => fun x => (D.g x - 1) i j) =
      fun D => partial₁ a (fun x => D.g x i j) := by
    funext D x
    simp only [diff,partial₁,Matrix.sub_apply,fderiv_sub_const]
  rwa [he] at hh

def inv (i j : Fin 3) (D : Sample L) (x : Ambient) := (D.g x)⁻¹ i j

theorem inv_value (i j : Fin 3) : Value (L := L) (fun _ => 1) (inv i j) := by
  refine ⟨fun D => (coord i j).contDiff.comp
    (Graph.inverse_smooth D.h.metric D.h.positive),2,by norm_num,fun D x _ => ?_⟩
  have he := Graph.op_inverse (D.h.positive x) D.h.lower_pos (fun v => (D.h.bounds x v).1)
  have hh := Graph.form_bound (D.g x)⁻¹ (RicciCoordinates.axis i) (RicciCoordinates.axis j)
  rw [RicciCoordinates.form_axis] at hh
  refine hh.trans ?_
  norm_num [RicciCoordinates.axis] at he ⊢
  exact he

theorem inv_derivative (i j a : Fin 3) :
    diff a (inv (L := L) i j) = fun D x =>
      ∑ b, (∑ c, -inv i c D x * partial₁ a (fun y => D.g y c b) x) * inv b j D x := by
  funext D x
  have hg := D.h.metric.differentiable (by simp) x
  have hb := (Graph.inverse_smooth D.h.metric D.h.positive).differentiable (by simp) x
  change RicciCoordinates.part a (fun y => (D.g y)⁻¹ i j) x = _
  have hinv : fderiv ℝ (fun y => (D.g y)⁻¹) x (RicciCoordinates.axis a) =
      -(D.g x)⁻¹ * fderiv ℝ D.g x (RicciCoordinates.axis a) * (D.g x)⁻¹ :=
    (Weighted.matrix_inverse isOpen_univ (by simp) D.h.metric.contDiffOn
      (fun y _ => (D.h.positive y).det_pos.ne')).2 x (mem_univ _) _
  rw [RicciCoordinates.part_coord hb, RicciCoordinates.part]
  refine (congrArg (fun A : RicciCoordinates.Mat 3 => A i j) hinv).trans ?_
  have he (c b : Fin 3) : partial₁ a (fun y => D.g y c b) x =
      fderiv ℝ D.g x (RicciCoordinates.axis a) c b := RicciCoordinates.part_coord hg _ _ _
  simp only [Matrix.mul_apply,Matrix.neg_apply,inv,he]

theorem inv_bounds (hL : 1 ≤ L) (n : ℕ) (hn : n ≤ 2) (i j : Fin 3) :
    Limited (inv (L := L) i j) n := by
  induction n generalizing i j with
  | zero => exact inv_value i j
  | succ n ih =>
    refine ⟨inv_value _ _,fun a => ?_⟩
    rw [inv_derivative]
    have hm (c d : Fin 3) :
        Limited (fun D : Sample L => partial₁ a (fun x => D.g x c d)) n := by
      have hh := (metric_diff hL a c d).limited
      have hn₁ : n ≤ 1 := by omega
      interval_cases n
      · exact hh.lower.lower
      · exact hh.lower
    exact Bounds.sum fun b => (Bounds.sum fun c =>
      (ih (by omega) i c).neg.mul (hm c b)).mul (ih (by omega) b j)

end Curvature.Initial.Annulus.Auxiliary.Defects
