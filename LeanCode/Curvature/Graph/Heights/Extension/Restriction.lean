import Curvature.Graph.Heights.Extension.Weak
import Curvature.Graph.Heights.Extension.First

/-!
# The Hessian as a bounded linear map on the ball

For `st:fd030-3:heights`, the L⁴ representative is exactly the
weak Hessian used in the original chart expression, almost everywhere
on the smaller ball. Its image lies in the symmetric forms a.e.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData CoreAtlas)
open Weighted (LocalSobolev Region vol)
open Labels (Index label working read)
open SmoothMap (rep rep_ae rep_smooth read_contDiff)
open Harmonic (volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N}
    {S : Selection p E} {i : Index S} (P : Ball S i)
    {Λ δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


private def liftLp {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure X} (f : U → X → V) (hf : ∀ u, MemLp (f u) 4 μ)
    (ha : ∀ u v, f (u+v) =ᵐ[μ] f u + f v)
    (hs : ∀ (t : ℝ) u, f (t • u) =ᵐ[μ] t • f u)
    {C : ℝ≥0∞} (hc : C < ⊤) (hb : ∀ u, eLpNorm (f u) 4 μ ≤ C * ‖u‖ₑ) :
    U →L[ℝ] Lp V 4 μ :=
  let L : U →ₗ[ℝ] Lp V 4 μ :=
    { toFun := fun u => (hf u).toLp _
      map_add' := fun u v => ((hf (u+v)).toLp_congr ((hf u).add (hf v)) (ha u v)).trans
        ((hf u).toLp_add (hf v))
      map_smul' := fun t u => ((hf (t • u)).toLp_congr ((hf u).const_smul t) (hs t u)).trans
        ((hf u).toLp_const_smul t) }
  L.mkContinuous C.toReal fun u => by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hc.ne enorm_ne_top) (hb u)
    change ‖(hf u).toLp _‖ ≤ _
    simpa only [Lp.norm_toLp,ENNReal.toReal_mul,toReal_enorm] using h

def hessian (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) :
    D.core.XSpace δ →L[ℝ] Lp Hess 4 P.μ :=
  liftLp (μ := P.μ) (U := D.core.XSpace δ) (V := Hess)
    (fun u => Graph.second (working S i) (read S i (rep D hd d u)))
    (P.Hessian_mem D hd d) (fun u v => by
      rw [SmoothMap.read_add S D hd d i u v]
      exact (SmoothMap.second_add (SmoothMap.chart_local S D hd d i u)
        (SmoothMap.chart_local S D hd d i v)).filter_mono
        (ae_mono (Measure.restrict_mono_set _ P.subset_working))) (fun t u => by
      rw [SmoothMap.read_smul S D hd d i t u]
      exact (SmoothMap.second_smul t (SmoothMap.chart_local S D hd d i u)).filter_mono
        (ae_mono (Measure.restrict_mono_set _ P.subset_working)))
    (ENNReal.mul_lt_top (by norm_num : (9:ℝ≥0∞) < ⊤) (P.sizeCost_finite D hd)) fun u =>
      (P.Hessian_bound D hd d u).trans_eq (mul_assoc ..).symm

theorem hessian_ae (u : D.core.XSpace δ) :
    ⇑(P.hessian D hd d u) =ᵐ[P.μ] Graph.second (working S i) (read S i (rep D hd d u)) :=
  (P.Hessian_mem D hd d u).coeFn_toLp

theorem hessian_symmetric (u : D.core.XSpace δ) :
    ∀ᵐ x ∂P.μ, ∀ v w, P.hessian D hd d u x v w = P.hessian D hd d u x w v := by
  filter_upwards [P.hessian_ae D hd d u,(P.weak_two D hd d u).symmetric] with x hx he
  rw [hx]
  exact he

end Curvature.Graph.Heights.Ball
