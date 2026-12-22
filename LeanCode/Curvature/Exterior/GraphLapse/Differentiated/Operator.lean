import Curvature.Exterior.GraphJets.Differentiated
import Curvature.Weighted.Elliptic.Euclidean.Low

/-!
# Differentiating the elliptic lapse operator

For `st:fd094-1:graph-lapse`, differentiate the drift and principal
coefficient with the same labelled Leibniz rule. The empty subset
gives both terms of the original operator on the differentiated
scalar. No second-order derivative of the drift is needed at order one.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Einstein (Mat)
open Interior (Space O J)
open GraphJets (contract commute_hessian hessian_smooth append_word word word_labels)
open Optical.Partition (D D_empty D_enum label injective_label mem_label)
open Extension.Ball.Density (D₁ D₂)
open Graph.JetBound (finite)
open Sobolev (axis directional)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {r : ℝ} {a : Space → Mat 3} {b : Space → Space}
    {w g : Space → ℝ} {z : Space} {q : ℕ}

theorem split_operator (a : Space → Mat 3) (b : Space → Space) (w : Space → ℝ) (z : Space) :
    J a b w z = contract (a z) (D₂ w z) + fderiv ℝ w z (b z) := by
  have he : fderiv ℝ w z = innerSL ℝ (D₁ w z) := Weighted.Elliptic.dual_eq fun _ => rfl
  rw [J,he,innerSL_apply_apply,real_inner_comm]
  rfl

theorem commute_first (hw : ContDiffOn ℝ ∞ w (O r)) (hz : z ∈ O r)
    (I : Finset ι) (v : ι → Space) :
    D I v (fderiv ℝ w) z = fderiv ℝ (D I v w) z := by
  have hd := hw.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)
  apply ContinuousLinearMap.ext
  intro y
  let L := ContinuousLinearMap.apply ℝ ℝ y
  have he : D I v (L ∘ fderiv ℝ w) z = L (D I v (fderiv ℝ w) z) := by
    rw [D_enum isOpen_ball (L.contDiff.comp_contDiffOn hd) hz _ _ (label I) (injective_label I)
      (mem_label I),D_enum isOpen_ball hd hz _ _ (label I) (injective_label I) (mem_label I),
      L.iteratedFDeriv_comp_left (hd.contDiffAt (isOpen_ball.mem_nhds hz)) (finite _)]
    rfl
  refine he.symm.trans ?_
  change directional (I.toList.map v) (directional [y] w) z = _
  rw [← append_word]
  exact Sobolev.directional_perm isOpen_ball (hw.of_le (finite _)) le_rfl List.perm_append_comm hz

private theorem D_add (hw : ContDiffOn ℝ ∞ w (O r)) (hg : ContDiffOn ℝ ∞ g (O r))
    (hz : z ∈ O r) (I : Finset ι) (v : ι → Space) :
    D I v (w+g) z = D I v w z + D I v g z := by
  have hsum : ContDiffOn ℝ ∞ (w+g) (O r) := hw.add hg
  rw [D_enum isOpen_ball hsum hz I v (label I) (injective_label I) (mem_label I),
    D_enum isOpen_ball hw hz I v (label I) (injective_label I) (mem_label I),
    D_enum isOpen_ball hg hz I v (label I) (injective_label I) (mem_label I),
    iteratedFDeriv_add_apply ((hw.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (finite _))
      ((hg.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (finite _))]
  rfl

theorem operator_smooth (ha : ContDiffOn ℝ ∞ a (O r)) (hb : ContDiffOn ℝ ∞ b (O r))
    (hw : ContDiffOn ℝ ∞ w (O r)) : ContDiffOn ℝ ∞ (J a b w) (O r) := by
  have hm := (contract.contDiff.comp_contDiffOn ha).clm_apply (hessian_smooth isOpen_ball hw)
  have hd := (hw.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply hb
  exact (hm.add hd).congr fun x _ => split_operator a b w x

def contribution [DecidableEq ι] (a : Space → Mat 3) (b : Space → Space) (w : Space → ℝ)
    (z : Space) (I : Finset ι) (v : ι → Space) (S : Finset ι) :=
  contract (D S v a z) (D (I \ S) v (D₂ w) z) +
    D (I \ S) v (fderiv ℝ w) z (D S v b z)

variable (ha : ContDiffOn ℝ ∞ a (O r)) (hb : ContDiffOn ℝ ∞ b (O r))
    (hw : ContDiffOn ℝ ∞ w (O r)) (hz : z ∈ O r)

include ha hb hw hz in
theorem labelled_operator [DecidableEq ι] (I : Finset ι) (v : ι → Space) :
    D I v (J a b w) z = ∑ S ∈ I.powerset, contribution a b w z I v S := by
  have hh := hessian_smooth isOpen_ball hw
  have hd := hw.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)
  let L := (ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ)).flip
  have hm : ContDiffOn ℝ ∞ (fun x => contract (a x) (D₂ w x)) (O r) :=
    (contract.contDiff.comp_contDiffOn ha).clm_apply hh
  have ht := hd.clm_apply hb
  have he : J a b w =
      (fun x => contract (a x) (D₂ w x)) + fun x => fderiv ℝ w x (b x) :=
    funext (split_operator a b w)
  rw [he,D_add hm ht hz]
  unfold contribution
  rw [Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Optical.Partition.bilinear isOpen_ball ha hh contract I v hz)
    (Optical.Partition.bilinear isOpen_ball hb hd L I v hz)

include hw hz in
private theorem empty_contribution [DecidableEq ι] (a : Space → Mat 3) (b : Space → Space)
    (I : Finset ι) (v : ι → Space) :
    contribution a b w z I v ∅ = J a b (D I v w) z := by
  rw [contribution,D_empty,D_empty,Finset.sdiff_empty,commute_hessian isOpen_ball hw hz,
    commute_first hw hz,split_operator]

include ha hb hw hz in
theorem word_equation (σ : Fin q → Fin 3) :
    J a b (word σ w) z =
      word σ (J a b w) z - ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅,
        contribution a b w z Finset.univ (axis ∘ σ) S := by
  let I := (Finset.univ : Finset (Fin q))
  let v := axis ∘ σ
  have he := (word_labels isOpen_ball hw σ).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  have he' : D₂ (word σ w) z = D₂ (D I v w) z := by
    rw [D₂,D₂,(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [word_labels isOpen_ball (operator_smooth ha hb hw) σ hz, labelled_operator ha hb hw hz,
    ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset I),add_sub_cancel_left,
    empty_contribution hw hz,split_operator,split_operator,he',he.fderiv_eq]

end Curvature.Exterior.GraphLapse
