import Curvature.Initial.CapIncrements.Basic
import Curvature.Initial.CapTests
import Curvature.Initial.ScaledDirections.Basic

/-!
# Round first derivative estimates for the normal

For `st:fg084-1:cap-increments`, use ellipticity at the fixed point
and the pointwise version of (G2). The spatial differential is smooth
in angle by restricting the differential of the radial lift.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapIncrements
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart frame)
open Coercivity (velocity size smallDisk)
open DiagonalCaps (Geometry Caps)
open StructuredSymbol (Pair)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Cap.Outer (Ω lift opened mem smooth_lift)
open Coercivity (radial radial_unit)

theorem norm_normal (G : Geometry) (x : Space) (w : Sphere) : ‖G.N w x‖ ≤ 2 := by
  have he : 1/2 * ‖G.N w x‖^2 ≤ G.metric.dot x (G.N w x) (G.N w x) :=
    (G.elliptic x _).1
  rw [G.unit] at he
  nlinarith

theorem norm_square (G : Geometry) (x V : Space) : ‖V‖^2 ≤ 2 * G.metric.length x V ^ 2 := by
  rw [G.metric.length_sq (mem_univ x)]
  have he : 1/2 * ‖V‖^2 ≤ G.metric.dot x V V := (G.elliptic x V).1
  linarith

variable (P : Pair) (x : Space)

theorem normal_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (fun w => P.G.N w x) := by
  let L := ContinuousLinearMap.inl ℝ Space Space
  have hu := smooth_lift P.phase_smooth
  have hd : ContDiffOn ℝ ∞ (lift (fun z => fderiv ℝ (P.G.phase z.2).u z.1)) Ω := by
    refine ((hu.fderiv_of_isOpen opened (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_comp
      (contDiffOn_const (c := L))).congr fun z hz => ?_
    have h := (hu.contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)
    exact (h.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
  let V := fun y : Space => P.G.metric.grad (P.G.phase (radial y)).u x
  have hg (w : Sphere) : ContDiffAt ℝ ∞ V w.val :=
    (contDiffAt_const (c := (P.G.metric.dot x).inverse)).clm_apply
      ((hd.contDiffAt (opened.mem_nhds (mem x w))).comp w.val
        (contDiffAt_const.prodMk contDiffAt_id))
  intro w
  have hp : 0 < P.G.metric.dot x (V w.val) (V w.val) :=
    P.G.metric.pos (mem_univ _) ((P.G.phase _).nonzero x (mem_univ _))
  have hs := ((contDiffAt_const (c := P.G.metric.dot x)).clm_apply (hg w)).clm_apply (hg w)
  have hn := ((hs.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul (hg w)
  have he : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ (fun z => P.G.N (radial z.val) x) w :=
    hn.contMDiffAt.comp w (contMDiff_coe_sphere w)
  simpa only [radial_unit] using he

theorem component_smooth (j : Fin 3) :
    ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun w => P.G.N w x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.comp (normal_smooth P x)

theorem size_one (F : Sphere → ℝ) (w : Sphere) :
    size F 1 w ^ 2 = ∑ i, (AngularChain.d F w (frame w i))^2 := by
  rw [size,Real.sq_sqrt (Coercivity.square_nonneg ..),Coercivity.square_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Coercivity.square,Fintype.sum_subsingleton _ Fin.elim0]
  rfl

theorem component_first (w : Sphere) (j : Fin 3) :
    size (fun z => P.G.N z x j) 1 w ≤ 2 * P.C₁ := by
  let V := fun z => P.G.N z x
  have hd := (AngularChain.extension (normal_smooth P x w)).differentiableAt (by simp)
  have he (v : planeAt w) : AngularChain.d (fun z => P.G.N z x j) w v =
      (AngularChain.d V w v) j :=
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp w.val
      hd.hasFDerivAt).fderiv) v.val
  have hc := zero_le_one.trans P.C₁_ge
  apply le_of_sq_le_sq _ (by positivity)
  have hh := pow_le_pow_left₀ (show 0 ≤ P.G.dNLength w x from Real.sqrt_nonneg _)
    (P.g2.dN_bound hc w x) 2
  rw [Geometry.dNLength,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hh
  rw [size_one]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ) by norm_num)).trans
    (by nlinarith [sq_nonneg P.C₁]))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [he]
  have h := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (AngularChain.d V w (frame w i)) j) 2
  rw [Real.norm_eq_abs,sq_abs] at h
  exact h.trans (norm_square P.G x _)

end Curvature.Initial.CapIncrements
