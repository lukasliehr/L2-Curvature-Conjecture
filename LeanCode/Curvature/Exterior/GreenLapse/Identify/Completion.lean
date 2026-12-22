import Curvature.Calculus.LapseEnergy.Tests
import Curvature.Green.Inverse
import Curvature.Green.Laplacian

/-!
# Compact approximation and uniqueness for a smooth Poisson solution

For `st:fd094-1:green-lapse`, put the value and the differential in
the same closed graph. The compact test equation then identifies the
representative of the energy inverse. No assumption on the behaviour
of pointwise level sets is used.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Exterior.GreenLapse.Identify

open Hilbert Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure laplacian)
open Green.LapseEnergy (norm_d)

local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {w v : M → ℝ} {S : ℝ}

theorem difference (hg : IsRiemannian I g) (U : Ortho hg)
    (hv : ContMDiff I R ∞ v) (hw : ContMDiff I R ∞ w) :
    d hg U (v - w) = d hg U v - d hg U w := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  funext x
  rw [Pi.sub_apply,d,d,d,gradient,gradient,gradient,
    mvfderiv_sub (hv.mdifferentiable (by simp) x) (hw.mdifferentiable (by simp) x),
    map_sub,map_sub]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

omit [T2Space M] in
theorem frame_mem (hw : ContMDiff I R ∞ w)
    (h2 : MemLp (hg.differentialNorm w) 2 (volumeMeasure hg)) :
    MemLp (d hg (frame hg) w) 2 (volumeMeasure hg) := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  have hm : Measurable (d hg (frame hg) w) :=
    (frame hg).measurable_toCoords (Sections.gradient_measurable hg hw)
  exact h2.mono hm.aestronglyMeasurable
    (.of_forall fun x => (norm_d hg (frame hg) w x).trans_le (Real.le_norm_self _))

omit [T2Space M] in
theorem graph (hw : ContMDiff I R ∞ w) (h6 : MemLp w 6 (volumeMeasure hg))
    (h2 : MemLp (hg.differentialNorm w) 2 (volumeMeasure hg))
    (v : ℕ → M → ℝ) (hv : ∀ n, ContMDiff I R ∞ (v n)) (hk : ∀ n, HasCompactSupport (v n))
    (h : Tendsto (fun n => eLpNorm (v n - w) 6 (volumeMeasure hg) +
      eLpNorm (hg.differentialNorm (v n - w)) 2 (volumeMeasure hg)) atTop (𝓝 0)) :
    EnergyGraph (volumeMeasure hg) (tests M) (differential hg (frame hg))
      w (d hg (frame hg) w) := by
  let t (n : ℕ) : tests M := ⟨v n,hv n,hk n⟩
  have he (n : ℕ) : eLpNorm (differential hg (frame hg) (t n) - d hg (frame hg) w) 2
      (volumeMeasure hg) = eLpNorm (hg.differentialNorm (v n - w)) 2 (volumeMeasure hg) := by
    change eLpNorm (d hg (frame hg) (v n) - _) _ _ = _
    rw [← difference hg (frame hg) (hv n) hw, ← eLpNorm_norm]
    exact congrArg (fun f => eLpNorm f 2 (volumeMeasure hg))
      (funext fun x => norm_d hg (frame hg) (v n - w) x)
  apply (EnergyGraph.iff_sum h6 (frame_mem hw h2)).mpr
  refine ⟨t,?_⟩
  simp_rw [he]
  exact h

theorem unique (hS : SobolevBound hg S) (hw : ContMDiff I R ∞ w)
    (h : EnergyGraph (volumeMeasure hg) (tests M) (differential hg (frame hg))
      w (d hg (frame hg) w))
    (F : Green.Source hg) (hF : ⇑F =ᵐ[volumeMeasure hg] fun x => -laplacian hg w x) :
    ⇑(Green.inverse hS F).value =ᵐ[volumeMeasure hg] w ∧
    ∀ᵐ x ∂volumeMeasure hg, covector (Green.inverse hS F) x = mvfderiv I w x := by
  obtain ⟨u,hu,hd⟩ := (EnergySpace.graph_iff (data hg (frame hg) hS)).mp h
  have hc : ∀ᵐ x ∂volumeMeasure hg, covector (h := hS) u x = mvfderiv I w x := by
    filter_upwards [hd] with x hx
    rw [covector,hx]
    exact ContinuousLinearMap.ext (evaluate_d hg (frame hg) w x)
  suffices he : u = Green.inverse hS F by rw [← he]; exact ⟨hu,hc⟩
  apply Green.inverse_test_unique hS F
  intro t
  have hw' : ContMDiffOn I R 2 w univ :=
    hw.contMDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have ht : Green.Test univ 1 t.val :=
    ⟨(smooth t).contMDiffOn.of_le (by simp),(compact t).comp_homeomorph (Homeomorph.Set.univ M)⟩
  have he := (Green.laplacian_parts hg isOpen_univ hw' ht).2.2
  rw [setIntegral_univ,setIntegral_univ] at he
  calc
    _ = ∫ x, Green.pair g (mvfderiv I w) (mvfderiv I t.val) x ∂volumeMeasure hg := by
      exact integral_congr_ae (hc.mono fun x hx => by rw [Green.pair,Green.pair,hx])
    _ = ∫ x, -(t.val x * laplacian hg w x) ∂volumeMeasure hg := by
      rw [integral_neg,he,neg_neg]
    _ = _ := integral_congr_ae (hF.mono fun _ hx => by rw [hx,neg_mul,mul_comm])

end Curvature.Exterior.GreenLapse.Identify
