import Curvature.Graph.ExactH.Normal

/-!
# Smooth graph coefficients on first jets

All formulas are smooth near each spacelike jet where the reference
time vector is timelike. Differentiability is in both the ambient
parameter and the slope.

See `st:graph-a:exact-H`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)

variable {G : MetricField} {Z : WaveMap} {z : Param} {p : Slope}
    {O : Set Einstein.X} {V : Set Param} {Ω : Set X} {f : X → ℝ} {x : X}

theorem tangent_smooth (hV : IsOpen V) (hZ : ContDiffOn ℝ ∞ Z V)
    (hz : z ∈ V) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun w : Param × Slope => tangent Z w.1 w.2 i) (z,p) := by
  have hd : ContDiffAt ℝ ∞ (fun w : Param × Slope => fderiv ℝ Z w.1) (z,p) :=
    ((hZ.fderiv_of_isOpen hV (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).contDiffAt
      (hV.mem_nhds hz)).comp _ contDiffAt_fst
  exact (hd.clm_apply contDiffAt_const).add
    ((contDiffAt_snd.clm_apply contDiffAt_const).smul (hd.clm_apply contDiffAt_const))

variable (hG : Chart.IsMetricOn G O) (hV : IsOpen V) (hZ : ContDiffOn ℝ ∞ Z V)
    (hm : MapsTo Z V O)
include hG hV hZ hm

theorem induced_smooth (hz : z ∈ V) :
    ContDiffAt ℝ ∞ (fun w : Param × Slope => induced G Z w.1 w.2) (z,p) := by
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] RicciCoordinates.Mat 3 := LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hg : ContDiffAt ℝ ∞ (fun w : Param × Slope => G (Z w.1)) (z,p) :=
    ((hG.smooth.comp hZ hm).contDiffAt (hV.mem_nhds hz)).comp (f := Prod.fst) (z,p) contDiffAt_fst
  exact L.contDiff.contDiffAt.comp (z,p) (f := fun w : Param × Slope =>
    fun i j => G (Z w.1) (tangent Z w.1 w.2 i) (tangent Z w.1 w.2 j))
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (hg.clm_apply (tangent_smooth hV hZ hz i)).clm_apply (tangent_smooth hV hZ hz j))

theorem inverse_smooth (hz : z ∈ V) (hp : (induced G Z z p).PosDef) :
    ContDiffAt ℝ ∞ (fun w : Param × Slope => (induced G Z w.1 w.2)⁻¹) (z,p) :=
  (HarmonicBackground.inverse_frobenius hp.det_pos.ne').1.comp (f := fun w : Param × Slope => induced G Z w.1 w.2) (z,p) (induced_smooth hG hV hZ hm hz)

theorem projected_smooth (hz : z ∈ V) (hp : (induced G Z z p).PosDef) :
    ContDiffAt ℝ ∞ (fun w : Param × Slope => projected G Z w.1 w.2) (z,p) := by
  have hd : ContDiffAt ℝ ∞ (fun w : Param × Slope => fderiv ℝ Z w.1) (z,p) :=
    ((hZ.fderiv_of_isOpen hV (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).contDiffAt
      (hV.mem_nhds hz)).comp _ contDiffAt_fst
  have ht : ContDiffAt ℝ ∞ (fun w : Param × Slope => timeVector Z w.1) (z,p) :=
    hd.clm_apply contDiffAt_const
  have hg : ContDiffAt ℝ ∞ (fun w : Param × Slope => G (Z w.1)) (z,p) :=
    ((hG.smooth.comp hZ hm).contDiffAt (hV.mem_nhds hz)).comp (f := Prod.fst) (z,p) contDiffAt_fst
  apply ht.sub
  unfold tangential
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hi := (RicciCoordinates.coord i j).contDiff.contDiffAt.comp (z,p)
    (inverse_smooth hG hV hZ hm hz hp)
  exact (hi.mul ((hg.clm_apply (tangent_smooth hV hZ hz j)).clm_apply ht)).smul
    (tangent_smooth hV hZ hz i)

theorem normal_smooth
    (ht : ∀ z ∈ V, G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (hz : z ∈ V) (hp : (induced G Z z p).PosDef) :
    ContDiffAt ℝ ∞ (fun w : Param × Slope => normal G Z w.1 w.2) (z,p) := by
  have hg : ContDiffAt ℝ ∞ (fun w : Param × Slope => G (Z w.1)) (z,p) :=
    ((hG.smooth.comp hZ hm).contDiffAt (hV.mem_nhds hz)).comp (f := Prod.fst) (z,p) contDiffAt_fst
  have hv := projected_smooth hG hV hZ hm hz hp
  have hr := neg_pos.mpr (projected_negative hG (hm hz) (ht z hz) hp)
  exact ((((hg.clm_apply hv).clm_apply hv).neg.sqrt hr.ne').inv
    (Real.sqrt_pos.mpr hr).ne').smul hv

end Curvature.Graph
