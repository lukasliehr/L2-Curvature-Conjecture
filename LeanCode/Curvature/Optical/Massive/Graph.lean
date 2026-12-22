import Curvature.Optical.Massive.Graph.Uniform
import Curvature.Optical.Massive.Graph.Uniqueness
import Curvature.Optical.Massive.Graph.GradientIdentity

/-!
# Common graph and half-order inversion

Lemma `st:fd110-1:graph`. A single threshold and a single bound are
chosen before the slice and the block. The four Fourier isomorphisms
of `Models` carry the distributional equations, forward bounds and
inverse bounds, with the latter at most two. The two gradient maps
take values in the Sobolev spaces of the differentiated bundle.

The area realization uses the graph norm of the connection gradient.
`operator` is the action of the closure on that domain. `Solves` tests
the chart expression against compact scalar tests with values in the
component space. The maximal-domain equivalence identifies it with
the area graph.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (Cutoff hSize)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η c C : ℝ} {D : Block W} {P : Small C₀ h η}

local notation "V" => Area P.toPlane W
local notation "G" => D.gradGraph P.toPlane
local notation "Tc" => LinearPMap.closure (D.core P.toPlane)

/-- Area, frame and uniqueness statements for the same Fourier operators. -/
structure Conclusion (M : Models D P C) (hd : D.Clifford) : Prop where
  selfAdjoint : IsSelfAdjoint Tc
  domain : (Tc).domain = D.H1 P.toPlane
  maximal : ∀ z w : V, Solves D P z w ↔ (z,w) ∈ (Tc).graph
  action : ∀ u : G, (D.include₁ P.toPlane u,operator D P u) ∈ (Tc).graph
  bounds : ∀ u : G,
    (graphCost C)⁻¹ * ‖u‖ ≤ ‖D.include₁ P.toPlane u‖ + ‖operator D P u‖ ∧
    ‖D.include₁ P.toPlane u‖ + ‖operator D P u‖ ≤ graphCost C * ‖u‖
  plus : Function.Bijective (shift Tc Complex.I)
  minus : Function.Bijective (shift Tc (-Complex.I))
  inverse : ∀ {d : ℂ} (S : Shifted D P 0 1 d) (z : V),
    (M.pivotInverse S z,z) ∈ (shift Tc d).graph ∧ ‖M.inverse S z‖ ≤ graphCost C * ‖z‖
  adjoint : (M.pivotInverse M.plus).adjoint = M.pivotInverse M.minus
  zero : ∀ z : V, ‖read P z‖ ≤ graphCost C * ‖z‖ ∧ ‖z‖ ≤ graphCost C * ‖read P z‖
  one : ∀ u : G, Hs.physical zero_le_one (M.lift hd u) = read P (D.include₁ P.toPlane u) ∧
    ‖M.lift hd u‖ ≤ graphCost C * ‖u‖ ∧ ‖u‖ ≤ graphCost C * ‖M.lift hd u‖
  half : ∀ z : V,
    (z ∈ D.Hs P.toPlane hd.metric (1/2) ↔
      read P z ∈ Set.range (Hs.physical (show (0:ℝ) ≤ 1/2 by norm_num))) ∧
    hSize (1/2) (𝓕 (read P z) : L2Class 2 W) ≤
      ENNReal.ofReal (graphCost C) * D.HsSize P.toPlane hd.metric (1/2) z ∧
    D.HsSize P.toPlane hd.metric (1/2) z ≤
      ENNReal.ofReal (graphCost C) * hSize (1/2) (𝓕 (read P z) : L2Class 2 W)
  unique : ∀ {a b : ℝ} {d : ℂ} (S : Shifted D P a b d), d = Complex.I ∨ d = -Complex.I →
    ∀ (f : Hs a 2 W) (u : L1Loc 2 ℂ W), MemLp u.repr 2 volume →
      D.weakExpr P.toPlane u + d • L1Loc.injection u = complexInjection a f →
      u = physical S.nonneg (S.e.symm f)
  gradient : ∀ u : Hs (1/2) 2 W,
    ‖M.halfGradient.out u‖ ≤ graphCost C * ‖u‖ ∧
    ∀ (φ : Test 2 ℂ) (i : Fin 2), (complexInjection (-(1/2)) (M.halfGradient.out u)).val φ i =
      (D.weakGrad P.toPlane i (physical M.halfGradient.nonneg u)).val φ

theorem Models.conclusion (M : Models D P C) (hd : D.Clifford) : Conclusion M hd := by
  have hc : 12 ≤ graphCost C := by linarith [endpoint_ge (C := C),graphCost_ge (C := C)]
  have he : 2+4*C ≤ graphCost C := by
    have hh : 2+4*C ≤ endpointCost C := le_max_right _ _
    linarith [endpoint_ge (C := C),graphCost_ge (C := C)]
  have hw : 2 ≤ graphCost C := by linarith
  obtain ⟨hs,_,hp,hm⟩ := M.selfAdjoint hd
  refine ⟨hs,M.domain hd,fun z w => M.maximal hd,operator_graph hd,M.graph_bounds hd,
    hp,hm,fun S z => ⟨M.inverse_graph hd S z,M.inverse_le S z⟩,
    M.inverses hd,fun z => ?_,fun u => ?_,fun z => ⟨M.mem_half hd z,M.half hd z⟩,
    fun S => M.unique hd S,fun u => ?_⟩
  · have hh := unread_le P (read P z)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hh
    exact ⟨(read_le P z).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _)),
      hh.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))⟩
  · have hh := M.unlift_le hd (M.lift hd u)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hh
    exact ⟨M.lift_apply hd u,(M.lift_le hd u).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),
      hh.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩
  · have hC : 2*C ≤ graphCost C := by linarith
    exact ⟨(M.halfGradient.out_le u).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
      M.halfGradient.out_test u⟩

def OnSlices (C₀ c C : ℝ) (D : Block W) (hd : D.Clifford) : Prop :=
  ∀ {h η : ℝ} (P : Small C₀ h η), h + η ≤ c → ∃ M : Models D P C, Conclusion M hd

theorem Uniform.onSlices (H : Uniform C₀ c C D) (hd : D.Clifford) : OnSlices C₀ c C D hd :=
  fun P hs => ⟨(H P hs).some,Models.conclusion _ hd⟩

theorem common_graph (cut : Cutoff) (hC₀ : 1 ≤ C₀) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ (2*C₀)⁻¹ ∧ 1 ≤ C ∧ 1 ≤ graphCost C ∧
      OnSlices C₀ c C block₁ clifford₁ ∧ OnSlices C₀ c C block₂ clifford₂ ∧
      OnSlices C₀ c C block₁.extra clifford₁.extra ∧ OnSlices C₀ c C block₂.extra clifford₂.extra := by
  obtain ⟨c,C,hc,hle,hC,h₁,h₂,h₃,h₄⟩ := common cut hC₀
  exact ⟨c,C,hc,hle,hC,graphCost_one,h₁.onSlices clifford₁,h₂.onSlices clifford₂,
    h₃.onSlices clifford₁.extra,h₄.onSlices clifford₂.extra⟩

end Curvature.Optical.Massive.Graph
