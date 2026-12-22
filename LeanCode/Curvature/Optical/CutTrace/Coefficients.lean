import Curvature.Optical.CutTrace.Frame
import Curvature.Heat.Plane.Flux

/-!
# Reciprocal density and lapse as multipliers

The lapse derivative is obtained from the two torsion one-forms,
so it does not require the lapse itself to have spatial decay.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sharp.Frame (basis SlabField)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s K η t B D : ℝ} (H : Hodge.Setting s E M) {z : Base}

local notation "W" => ClosedData.cylinder 0 s X

structure Controls (B : ℝ) : Prop where
  chi : ∀ i j, Controlled s (second H H.χ i j) B
  kP : ∀ i j, Controlled s (second H H.kP i j) B
  kappa : ∀ i, Controlled s (first H H.kappa i) B
  kappaBar : ∀ i, Controlled s (first H H.kappaBar i) B
  zeta : ∀ i, Controlled s (first H H.zeta i) B

theorem lapse_derivative (hz : z ∈ W) (u : X) :
    fderiv ℝ (fun y => H.n (z.1,y)) z.2 u =
      H.n z * (oneFormEquiv X (H.kappa z) u - oneFormEquiv X (H.kappaBar z) u) := by
  have hn := H.P.n_pos (H.on_face hz)
  have he := (Real.hasDerivAt_log hn.ne').comp_hasFDerivAt z.2
    ((smooth_slice H.n_smooth hz.1).differentiable (by simp) _).hasFDerivAt
  rw [Hodge.Geometry.kappaBar,Pi.sub_apply,map_sub,LinearMap.sub_apply,sub_sub_cancel,
    Hodge.Geometry.v,Hodge.Geometry.dP,BroadFace.Chart.dP_apply]
  change _ = H.n z * fderiv ℝ (Real.log ∘ (fun y => H.n (z.1,y))) z.2 u
  rw [he.fderiv,smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]

def lapseMajorant (t : ℝ) (x : X) :=
  ∑ i, (|first H H.kappa i (t,x)| + |first H H.kappaBar i (t,x)|)

namespace Assumptions

variable {H} {P : Planar.Geometry K s} (h : Assumptions H P η)
include h

theorem J_eq (ht : t ∈ Icc 0 s) : (fun y => H.J (t,y)) = (P.P t).ρ := by
  funext y
  rw [Hodge.Geometry.J,Hodge.Geometry.gram,← h.metric (t,y) (ClosedData.mem ht),
    Heat.Plane.Comparable.ρ]
  exact congrArg (fun m => √(Matrix.det m)) ((P.P t).gram_eq y)

theorem invJ_coeff (ht : t ∈ Icc 0 s) :
    Coefficient (fun x => (H.J (t,x))⁻¹) (K^3) := by
  have he := h.J_eq ht
  change Coefficient (fun x => ((fun y => H.J (t,y)) x)⁻¹) _
  rw [he]
  let L := P.leaf t ht
  refine ⟨L.inv_density_smooth,fun x => ?_,?_⟩
  · rw [abs_of_pos (inv_pos.mpr ((P.P t).density_pos x))]
    apply (L.inv_density_le x).trans
    simpa only [pow_one] using pow_le_pow_right₀ h.one_le (by decide : 1 ≤ 3)
  · have hh := L.inv_gradient_bound (h.coordinates.density t ht)
    refine le_trans (le_of_eq (eLpNorm_congr_norm_ae ?_)) hh
    exact .of_forall fun x => (Initial.EntireGraph.norm_gradient _ x).symm

theorem lapse_bound (hz : z ∈ W) :
    ‖fderiv ℝ (fun y => H.n (z.1,y)) z.2‖ ≤ K^2 * lapseMajorant H z.1 z.2 := by
  have hk := h.pos
  have hn := H.P.n_pos (H.on_face hz)
  have hm : 0 ≤ lapseMajorant H z.1 z.2 :=
    Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [lapse_derivative H hz,norm_mul,Real.norm_of_nonneg hn.le]
  have hu : ‖oneFormEquiv X (H.kappa z) u - oneFormEquiv X (H.kappaBar z) u‖ ≤
      K * ‖u‖ * lapseMajorant H z.1 z.2 := by
    conv_lhs => rw [frameExpansion H hz u]
    rw [map_sum,map_sum,← Finset.sum_sub_distrib,lapseMajorant,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (h.coefficient_norm hz u i) (norm_sub_le _ _)
      (norm_nonneg _) (by positivity)
  exact (mul_le_mul (h.lapse z hz) hu (norm_nonneg _) hk.le).trans_eq (by ring)

end Assumptions

theorem Controls.lapse_majorant_bound {H : Hodge.Setting s E M} (h : Controls H B)
    (ht : t ∈ Icc 0 s) : eLpNorm (lapseMajorant H t) 2 volume ≤ ENNReal.ofReal (4*B) := by
  have hb := ((h.kappa 0).half t ht).nonneg
  let m (i : Pair) (x : X) := |first H H.kappa i (t,x)| + |first H H.kappaBar i (t,x)|
  have hm {g : X → ℝ} (hg : Positive (1/2) g B) : MemLp (fun x => |g x|) 2 volume := by
    obtain ⟨ha,u,_,he⟩ := hg
    exact ((Lp.memLp (Sobolev.Hs.realPhysical ha u)).ae_eq he).norm
  have h₁ (i) := hm ((h.kappa i).half t ht)
  have h₂ (i) := hm ((h.kappaBar i).half t ht)
  have he : lapseMajorant H t = ∑ i, m i := by
    funext x
    rw [Finset.sum_apply]
    rfl
  have hx (i) : eLpNorm (m i) 2 volume ≤ ENNReal.ofReal B + ENNReal.ofReal B := by
    refine (eLpNorm_add_le (h₁ i).1 (h₂ i).1 (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
    exact add_le_add ((eLpNorm_norm (fun y => first H H.kappa i (t,y))).trans_le ((h.kappa i).half t ht).two)
      ((eLpNorm_norm (fun y => first H H.kappaBar i (t,y))).trans_le ((h.kappaBar i).half t ht).two)
  rw [he]
  refine (eLpNorm_sum_le (fun i _ => ((h₁ i).add (h₂ i)).1)
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  rw [Fin.sum_univ_two,show 4*B = (B+B)+(B+B) by ring]
  simp only [ENNReal.ofReal_add hb hb,ENNReal.ofReal_add (add_nonneg hb hb) (add_nonneg hb hb)]
  exact add_le_add (hx 0) (hx 1)

theorem Assumptions.lapse_coeff {H : Hodge.Setting s E M} {P : Planar.Geometry K s}
    (h : Assumptions H P η) (hc : Controls H B) (hB : B ≤ D)
    (ht : t ∈ Icc 0 s) :
    Coefficient (fun x => H.n (t,x)) (K + K^2 * (4*D)) := by
  have hk := h.pos
  have hd := ((hc.kappa 0).half t ht).nonneg.trans hB
  refine ⟨smooth_slice H.n_smooth ht,fun y => ?_,?_⟩
  · have hy : (t,y) ∈ W := ClosedData.mem ht
    rw [abs_of_pos (H.P.n_pos (H.on_face hy))]
    exact (h.lapse _ hy).trans (le_add_of_nonneg_right (by positivity))
  · have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume)
      (f := fderiv ℝ (fun y => H.n (t,y))) (g := lapseMajorant H t)
      (c := K^2) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ lapseMajorant H t x from
          Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact h.lapse_bound (z := (t,x)) (ClosedData.mem ht)) 2
    refine (hh.trans (mul_le_mul_right (hc.lapse_majorant_bound ht) _)).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg K)).trans
        (le_add_of_nonneg_left hk.le))

end Curvature.Optical.CutTrace
