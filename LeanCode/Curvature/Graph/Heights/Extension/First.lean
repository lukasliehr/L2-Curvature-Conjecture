import Curvature.Graph.Heights.Basic
import Curvature.Graph.SmoothMap.Labels

/-!
# Continuous linear first jets on the closed ball

For `st:fd030-3:heights`, keep the full continuous representatives
used in the graph equation. Evaluation at the center is therefore
the same linear functional for all the local translations.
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


def valueLinear (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) :
    D.core.XSpace δ →ₗ[ℝ] C(P.K,ℝ) where
  toFun u := ⟨fun x => read S i (rep D hd d u) x,
    (((read_contDiff S D hd d i u).continuousOn).mono P.closed_target).restrict⟩
  map_add' u v := by
    ext x
    exact congrFun (SmoothMap.read_add S D hd d i u v) _
  map_smul' t u := by
    ext x
    exact congrFun (SmoothMap.read_smul S D hd d i t u) _

def value (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (_hc : E.Controlled g Λ) :
    D.core.XSpace δ →L[ℝ] C(P.K,ℝ) :=
  (P.valueLinear D hd d).mkContinuous (Labels.constant S D hd Λ) fun u =>
    (ContinuousMap.norm_le _ (mul_nonneg (zero_le_one.trans (Labels.one_le_constant S D hd Λ))
      (norm_nonneg u))).mpr fun _ => SmoothMap.rep_bound S D hd d Λ u _

theorem value_apply (u : D.core.XSpace δ) (x : P.K) :
    P.value D hd d hc u x = read S i (rep D hd d u) x := rfl

def slopeLinear (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) :
    D.core.XSpace δ →ₗ[ℝ] C(P.K,Slope) where
  toFun u := ⟨fun x => fderiv ℝ (read S i (rep D hd d u)) x,
    (((read_contDiff S D hd d i u).continuousOn_fderiv_of_isOpen
      (label S i).open_target le_rfl).mono P.closed_target).restrict⟩
  map_add' u v := by
    apply ContinuousMap.ext
    intro x
    change fderiv ℝ (read S i (rep D hd d (u+v))) _ = _
    rw [SmoothMap.read_add,fderiv_add (SmoothMap.read_diff S D hd d i u (P.inside x.property))
      (SmoothMap.read_diff S D hd d i v (P.inside x.property))]
    rfl
  map_smul' t u := by
    apply ContinuousMap.ext
    intro x
    change fderiv ℝ (read S i (rep D hd d (t • u))) _ = _
    rw [SmoothMap.read_smul,fderiv_const_smul (SmoothMap.read_diff S D hd d i u (P.inside x.property))]
    rfl

private def bounded_linear {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →ₗ[ℝ] V) (C : ℝ) (h : ∀ u, ‖L u‖ ≤ C * ‖u‖) : U →L[ℝ] V :=
  L.mkContinuous C h

def slope (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (hc : E.Controlled g Λ) :
    D.core.XSpace δ →L[ℝ] C(P.K,Slope) :=
  bounded_linear (U := D.core.XSpace δ) (V := C(P.K,Slope)) (P.slopeLinear D hd d)
    (Labels.constant S D hd Λ) fun u =>
    (ContinuousMap.norm_le _ (mul_nonneg (zero_le_one.trans (Labels.one_le_constant S D hd Λ))
      (norm_nonneg u))).mpr fun x => SmoothMap.slope_bound S D hd d hc i u (P.closed_target x.property)

theorem slope_apply (u : D.core.XSpace δ) (x : P.K) :
    P.slope D hd d hc u x = fderiv ℝ (read S i (rep D hd d u)) x := rfl

def evaluate (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (hc : E.Controlled g Λ) :
    D.core.XSpace δ →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨P.x₀,P.subset P.center⟩ : P.K)).comp (P.value D hd d hc)

theorem evaluate_apply (u : D.core.XSpace δ) :
    P.evaluate D hd d hc u = read S i (rep D hd d u) P.x₀ := rfl

end Curvature.Graph.Heights.Ball
