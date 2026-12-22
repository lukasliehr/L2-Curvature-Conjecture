import Curvature.Initial.ShellPointwise.Basic
import Curvature.Initial.SelectedCartesian.Sphere
import Curvature.Initial.SelectedRound.Hessian

/-!
# Round Hessian of the normal error

Polarize each Cartesian component using the exact diagonal
estimate. Reassemble the round square sum in the packet norm
using the prescribed orthonormal angular basis.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellPointwise
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (frame)
open SelectedCartesian (da dN core core_open mem_outer)
open Bounds (GraphData Regular)
open RicciCoordinates (Mat form)
open Sobolev (axis classicalGradient)
open ShellOuter (Control)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {C η : ℝ} {g k : Field} {u : Seed} {r : Regular g u}
    {w : Sphere} {x : Ambient}
open AngularChain (H)
open SelectedCartesian (angular_normal)
open SelectedRound (direction tangent_vector polarize)
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

variable {A : Sphere → Ambient} (hA : ContMDiffAt (𝓡 2) 𝓘(ℝ,Ambient) ∞ A w)

theorem euclidean {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) {M : ℝ} (_hm : 0 ≤ M)
    (h : ∀ i, |v i| ≤ M) : ‖v‖ ≤ (Fintype.card ι : ℝ) * M := by
  refine le_trans (b := ∑ i, |v i|) ?_
    ((Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans_eq (by simp))
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => |v i|) (fun _ _ => abs_nonneg _)

include hA

theorem scalar_H (j : Fin 3) (a b : planeAt w) :
    H (fun z => A z j) w a b = H A w a b j := by
  let L : Ambient →L[ℝ] ℝ := EuclideanSpace.proj j
  have hh := AngularChain.second_at L.contDiff.contDiffAt hA a b
  rw [show fderiv ℝ L = fun _ => L from funext (fun _ => L.fderiv),
    fderiv_const_apply,_root_.zero_apply,_root_.zero_apply,zero_add] at hh
  exact hh

theorem jet_H (j : Fin 3) (a : Fin 2 → planeAt w) :
    Bounds.jets A 2 w j (fun i => (a i).val) = H A w (a 0) (a 1) j := by
  let L : Ambient →L[ℝ] ℝ := EuclideanSpace.proj j
  have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun z => A z j) w :=
    L.contDiff.contDiffAt.contMDiffAt.comp w hA
  have he : (fun i => (a i).val) = ![(a 0).val,(a 1).val] := by
    funext k
    fin_cases k <;> rfl
  rw [he,← scalar_H hA]
  exact (AngularChain.scalar hc _ _).2

theorem value_H (a : Fin 2 → planeAt w) :
    Bounds.value (Bounds.jets A 2 w) a = H A w (a 0) (a 1) :=
  PiLp.ext fun j => jet_H hA j a

theorem length_le {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i k j, |H A w (frame w i) (frame w k) j| ≤ B) :
    Bounds.length (frame w) (Bounds.jets A 2 w) ≤ 4 * B := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  refine le_trans (b := ∑ _ : Fin 3, ∑ _ : Fin 2 → Fin 2, B^2) ?_ ?_
  · refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
    rw [jet_H hA j (fun k => frame w (a k))]
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h _ _ _) 2)
  simp
  nlinarith [sq_nonneg B]

theorem length_of_diagonal {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ v : planeAt w, ‖v‖ = 1 → ‖H A w v v‖ ≤ B) :
    Bounds.length (frame w) (Bounds.jets A 2 w) ≤ 4 * B := by
  refine length_le hA hb fun i k j => ?_
  let V : Seed := fun p => A p.2 j
  have hc : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ V ((0:Ambient),w) := by
    let L : Ambient →L[ℝ] ℝ := EuclideanSpace.proj j
    exact L.contDiff.contDiffAt.contMDiffAt.comp _ (hA.comp _ contMDiffAt_snd)
  have he (v e : planeAt w) :
      SelectedRound.form V w 0 v e = H A w v e j := scalar_H hA j v e
  have hd (v : planeAt w) (hv : ‖v‖ = 1) : |SelectedRound.form V w 0 v v| ≤ B := by
    rw [he]
    exact (PiLp.norm_apply_le _ _).trans (h v hv)
  rw [← he]
  exact polarize _ hd (SelectedRound.symmetric hc) _ _
    ((frame w).norm_eq_one _) ((frame w).norm_eq_one _)

omit hA

theorem smooth_error (r : Regular g u) (x : Ambient) :
    ContMDiff (𝓡 2) 𝓘(ℝ,Ambient) ∞ (fun z => r.N z x - z.val) :=
  (angular_normal r x).sub contMDiff_coe_sphere

theorem hessian_le (r : Regular g u) (w : Sphere) (x : Ambient) :
    hessian r w x ≤ 4 * (ddN r w x + 1) := by
  have hs := smooth_error r x w
  have ht := angular_normal r x w
  refine length_of_diagonal ht (add_nonneg (Real.sqrt_nonneg _) zero_le_one) fun v hv => ?_
  let d := direction v hv
  have hj := (((d.round_jet ht).sub d.arc_jet).eq (d.round_jet hs) .rfl).2
  rw [show d.tangentVector = v from rfl,sub_neg_eq_add] at hj
  have hu := Bounds.unit_le (frame w) (Bounds.jets (fun z => r.N z x - z.val) 2 w)
    ⟨fun _ => v,fun _ => hv⟩
  rw [value_H hs] at hu
  refine (norm_le_norm_sub_add _ (-w.val)).trans ?_
  rw [sub_neg_eq_add,hj,norm_neg,norm_eq_of_mem_sphere]
  exact add_le_add hu le_rfl

end Curvature.Initial.ShellPointwise
