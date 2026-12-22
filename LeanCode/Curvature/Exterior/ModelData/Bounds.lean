import Curvature.Exterior.ModelNorm
import Curvature.Exterior.ModelScales
import Curvature.Geometry.NormalFoliation.Evolution
import Curvature.Registration.SmallGraph.LineEstimates

/-!
# Model metric and first derivative on both time caps

Step 1 of `st:fd094-1:comparison`. The bound on a coordinate word of
length one controls a full matrix in the Euclidean entry norm. Adding
the four squared bounds gives the derivative length used in the small
graph theorem.
-/

open Metric Set
open scoped ENNReal ContDiff Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.ModelData

open Einstein (X SpatialVector Sym point metric eta jet entryNorm entryEquiv)
open Einstein.FixedCylinder (Development)
open Einstein.Filled.Ordered (Word array)
open Registration.SmallGraph (entryLength)
open Sobolev (axis)

variable {τ a t : ℝ} {C : ℕ → ℝ} {h k : Einstein.ConstraintFields.Field}
    {V : Set X} {G : X → Sym 4} {x : SpatialVector}

private theorem component (d : Development τ a C h k V G) (ht : t ∈ Icc (-τ) τ)
    (hx : x ∈ ball (0:SpatialVector) (5/4)) (i : ℕ) (w : Word i) :
    ENNReal.ofReal ‖array i (fun z => G z - eta) t x w‖ ≤ ENNReal.ofReal (C i * a) := by
  refine le_trans ?_ (d.small i)
  exact le_iSup₂_of_le i le_rfl (le_iSup_of_le w (le_iSup₂_of_le t ht
    (le_iSup₂_of_le x hx le_rfl)))

theorem value_bound (d : Development τ a C h k V G) (hc : 0 ≤ C 0 * a)
    (ht : t ∈ Icc (-τ) τ) (hx : x ∈ ball (0:SpatialVector) (5/4)) :
    entryNorm (G (point t x) - eta) ≤ C 0 * a := by
  have H := (ENNReal.ofReal_le_ofReal_iff hc).mp (component d ht hx 0 Fin.elim0)
  change ‖entryEquiv 4 (Sobolev.directional ((List.ofFn Fin.elim0).map axis)
    (fun z => G z - eta) (point t x))‖ ≤ _ at H
  simpa only [List.ofFn_zero,List.map_nil,Sobolev.directional,Einstein.norm_entryEquiv] using H

theorem jet_bound (d : Development τ a C h k V G) (hc : 0 ≤ C 1 * a)
    (ht : t ∈ Icc (-τ) τ) (hx : x ∈ ball (0:SpatialVector) (5/4)) (i : Fin 4) :
    entryNorm (jet G (point t x) i) ≤ C 1 * a := by
  have H := (ENNReal.ofReal_le_ofReal_iff hc).mp (component d ht hx 1 (fun _ => i))
  rw [Einstein.FixedCylinder.array_sub le_rfl] at H
  change ‖entryEquiv 4 (Sobolev.directional ((List.ofFn (fun _ : Fin 1 => i)).map axis)
    G (point t x))‖ ≤ _ at H
  simpa only [List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil,
    Sobolev.directional,Einstein.norm_entryEquiv,jet] using H

theorem metric_derivative (ho : IsOpen V) (hs : ContDiffOn ℝ ∞ G V)
    {z : X} (hz : z ∈ V) (i j l : Fin 4) :
    fderiv ℝ (metric G) z (axis i) (axis j) (axis l) = (jet G z i).val j l := by
  have hn := ho.mem_nhds hz
  have hm := ((Einstein.metric_smooth hs).contDiffAt hn).differentiableAt (by simp)
  have hg := (hs.contDiffAt hn).differentiableAt (by simp)
  let L := (Einstein.entry 4 j l).comp (selfAdjoint.submodule ℝ (Einstein.Mat 4)).subtypeL
  have he : (fun y => metric G y (axis j) (axis l)) = L ∘ G :=
    funext fun _ => Einstein.metric_axis _ _ _ _
  rw [← NormalFoliation.form_derivative hm,he,(L.hasFDerivAt.comp z hg.hasFDerivAt).fderiv]
  rfl

theorem entryLength_bound (ho : IsOpen V) (hs : ContDiffOn ℝ ∞ G V) {z : X} (hz : z ∈ V)
    {b : ℝ} (hb : 0 ≤ b) (hjet : ∀ i, entryNorm (jet G z i) ≤ b) :
    entryLength (fderiv ℝ (metric G) z) ≤ 2 * b := by
  rw [entryLength,Real.sqrt_le_iff]
  refine ⟨by positivity,le_trans (b := ∑ _ : Fin 4, b^2) ?_ ?_⟩
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [metric_derivative ho hs hz,← Einstein.entryNorm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hjet i) 2
  · apply le_of_eq
    simp
    ring

theorem derivative_bound (d : Development τ a C h k V G) (hc : 0 ≤ C 1 * a)
    (ht : t ∈ Icc (-τ) τ) (hx : x ∈ ball (0:SpatialVector) (5/4)) :
    entryLength (fderiv ℝ (metric G) (point t x)) ≤ 2 * C 1 * a := by
  rw [mul_assoc]
  exact entryLength_bound d.opened d.smooth (d.contains t ht x hx) hc (jet_bound d hc ht hx)

theorem low {K δ R η S : ℝ} (d : Development τ a C h k V G)
    (hc : ∀ q, 0 < C q) (hb : ModelScales.Bounds K δ (C 0) (C 1) τ R η S a)
    (ht : t ∈ Icc (-τ) τ) (hx : x ∈ ball (0:SpatialVector) (5/4)) :
    entryNorm (G (point t x) - eta) ≤ 1/400 ∧
      entryLength (fderiv ℝ (metric G) (point t x)) ≤ 1 :=
  ⟨(value_bound d (mul_nonneg (hc _).le hb.amplitude.1) ht hx).trans hb.metric,
    (derivative_bound d (mul_nonneg (hc _).le hb.amplitude.1) ht hx).trans hb.derivative⟩

end Curvature.Exterior.ModelData
