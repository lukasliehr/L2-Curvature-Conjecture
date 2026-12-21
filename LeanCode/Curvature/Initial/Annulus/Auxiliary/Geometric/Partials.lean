import Curvature.Initial.Annulus.Auxiliary.Geometric.Basic
import Curvature.Einstein.EuclideanNorms.Basic
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Cartesian component derivatives under the multi-index norm

For `st:initial-defects:aux` every ordered derivative is bounded
separately by the corresponding Sobolev norm. The two orders of a
mixed derivative are identified by commutation, without counting
that multi-index twice in the hypothesis.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Geometric
open Parabolic.Graph (Field Ambient)
open Parabolic.Continuation (Data)
open RicciCoordinates (Mat part)
open Sobolev (axis directional coordinateDirections multiplicity)
open Weighted (unweightedNorm)

variable {f g k : Field} {A : ℝ} {m : ℕ}

theorem derivative_norm (hf : ContDiff ℝ ∞ f) (w : List (Fin 3)) (hw : w.length ≤ m) :
    eLpNorm (directional (w.map axis) f) 2 volume ≤ unweightedNorm ⊤ m f := by
  let α := multiplicity w
  have hp := Sobolev.coordinateDirections_perm w
  have he : Weighted.degree α ≤ m := by
    have hh := hp.length_eq
    rw [Sobolev.coordinateDirections_length,List.length_map] at hh
    exact hh.ge.trans hw
  have hd : ContDiffOn ℝ m f univ :=
    hf.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have heq : directional (w.map axis) f = Mixed.derivs axis α f := by
    rw [Mixed.derivs_axis]
    exact funext fun _ => Sobolev.directional_perm isOpen_univ hd
      (by simpa using hw) hp (mem_univ _)
  have hh := Weighted.derivative_classical (Ω := ⊤) hd he
  have hm := Weighted.partial_le_unweightedNorm ⊤ f he
  rw [Weighted.vol_top] at hh hm
  rwa [heq,← eLpNorm_congr_ae hh]

theorem part_smooth (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (part i f) :=
  (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiff_const

theorem support (hf : ∀ x : Ambient, 1 < ‖x‖ → f x = 0) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Ambient) 1) ?_
  intro x hx
  exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (hf x h))

theorem support_part (hf : HasCompactSupport f) (i : Fin 3) : HasCompactSupport (part i f) :=
  (hf.fderiv ℝ).comp_left (g := fun D : Ambient →L[ℝ] Mat 3 => D (axis i)) rfl

theorem part_sub (g : Field) (i : Fin 3) : part i (fun x => g x - 1) = part i g := by
  funext x
  rw [part,part,fderiv_sub_const]

theorem cartesian (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    (h : cartesianNorm g k ≤ ENNReal.ofReal A) :
    eLpNorm k 2 volume ≤ ENNReal.ofReal A ∧
    (∀ i, eLpNorm (part i k) 2 volume ≤ ENNReal.ofReal A) ∧
    (∀ i, eLpNorm (part i g) 2 volume ≤ ENNReal.ofReal A) ∧
    ∀ i j, eLpNorm (part i (part j g)) 2 volume ≤ ENNReal.ofReal A := by
  have hg' := hg.sub (contDiff_const (c := (1:Mat 3)))
  have hb : unweightedNorm ⊤ 2 (fun x => g x - 1) ≤ ENNReal.ofReal A :=
    le_trans le_self_add h
  have hc : unweightedNorm ⊤ 1 k ≤ ENNReal.ofReal A :=
    le_trans le_add_self h
  refine ⟨(derivative_norm hk [] (m := 1) (by simp)).trans hc,
    fun i => (derivative_norm hk [i] (m := 1) (by simp)).trans hc,?_,?_⟩
  · intro i
    rw [← part_sub]
    exact (derivative_norm hg' [i] (m := 2) (by simp)).trans hb
  · intro i j
    rw [← part_sub g j]
    exact (derivative_norm hg' [i,j] (m := 2) (by simp)).trans hb

end Curvature.Initial.Annulus.Auxiliary.Geometric
