import Curvature.Strategy.Provisional.Preparation
import Curvature.Terminal.PreparedInput.Seed

/-!
# Prepared input for the reference buffers

Definition 131.19, `st:fm198-2:prepared`. `InputChoices` holds everything that is fixed before the
input, `PreparedInput` the input of size at most `ε_prep`. The pairs, the strip, the seed, the
phases and the size `d` are defined from them. This file adds the choices shared with Part 15 and
collects the assertions of the definition.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Initial
open Angular (Sphere)
open Annulus (CutoffInput Parameters)
open Continuity (Incoming)
open Extension.Classical (Matrix3)
open Local (rotate)
open Optical (Dx)
open Optical.NormalData (Sign plus minus ChartBounds)
open Parabolic.Graph (Ambient)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The choices with the seed choices and the exponent of a preparation of Part 15. -/
def InputChoices.ofPreparation (R : Strategy.Provisional.Preparation p)
    (W : ThresholdWitness R.seed) : InputChoices p := ⟨R.seed,R.β,R.range,W⟩

/-- For common choices the prepared seed is the seed of Part 15. -/
theorem PreparedInput.U_preparation {R : Strategy.Provisional.Preparation p}
    {W : ThresholdWitness R.seed} (D : PreparedInput (InputChoices.ofPreparation R W)) :
    D.U = R.U D.input D.strip_small := D.U_basis R.basis

namespace PreparedInput
variable {P : InputChoices p} (D : PreparedInput P)

/-- The strip theorem for the auxiliary pair at the fixed witness: in every orthonormal basis the
graph passes the time two, with the spatial estimates on each closed prefix and, for positive size,
the bootstrap estimates. The graphs depend smoothly on every smooth family of bases. -/
theorem strip_theorem : ∃ S : Strip.Uniform D.ε P.seed.strip.D₀ P.seed.strip.CL P.seed.strip.CG
      D.auxMetric D.auxSecond, Strip.Conclusions S ∧
    ∀ (B : StripSelection.Frame) (w : Sphere), ∀ z ∈ Continuity.box 2,
      (S.member (B.Q w) (B.orthogonal w)).graph.solution.f z =
        (P.seed.graph D.input D.strip_small B).f w z :=
  ⟨P.seed.strip.uniform D.input D.strip_small,(P.seed.strip.uniform _ _).conclusions,
    fun _ _ _ _ => rfl⟩

/-- **Definition** `st:fm198-2:prepared`, the assertions for an input of size `0 ≤ ε ≤ ε_prep`.
1. The physical and the auxiliary pair, with (A1) at `C₀^strip` for positive size.
2. The open image of `(-2,2) × ω^⊥` is `{-2 < x·ω < f_ω(2,x-(x·ω)ω)}`, it contains `B_{7/4}` and
the support of `φ`, and `f_ω` is the maximal incoming graph in every orthonormal basis.
3. The formulas for `U`, its joint smoothness, and `U = x·ω` at size zero.
4. The phases `p_-(x,ω) = U(x,ω)` and `p_+(x,ω) = -U(x,-ω)` with the pairing, the diffeomorphisms
and the prescribed normal derivative `-σ|d_xp_σ|` in the metric `g₀`.
5. The number `d` is the sum of the weighted norms with weak derivatives. -/
theorem assertions :
    (D.ε ∈ Icc (0:ℝ) P.εprep ∧
      (∀ x, D.g₀ x = D.joinedMetric ((4:ℝ) • x) ∧
        D.k₀ x = (4:ℝ) • D.joinedSecond ((4:ℝ) • x) ∧
        D.auxMetric x = 1 + p.cut.χ ((4:ℝ) • x) • (D.g₀ x - 1) ∧
        D.auxSecond x = p.cut.χ ((4:ℝ) • x) • D.k₀ x -
          ((1/3 : ℝ) * ∑ i, ∑ j, (D.auxMetric x)⁻¹ i j * (p.cut.χ ((4:ℝ) • x) • D.k₀ x) i j) •
            D.auxMetric x) ∧
      (0 < D.ε → Continuity.Prepared P.seed.strip.Cp D.ε D.auxMetric D.auxSecond)) ∧
    (∀ w : Sphere,
      D.strip w = {x | -2 < ⟪x,w.val⟫ ∧
        ⟪x,w.val⟫ < D.height w 2 (x - ⟪x,w.val⟫ • w.val)} ∧
      ball (0:Ambient) (7/4) ⊆ D.strip w ∧ tsupport P.spatial.φ ⊆ D.strip w ∧
      (∀ s ∈ Icc (-2:ℝ) 2, ∀ y : Ambient, ⟪y,w.val⟫ = 0 →
        D.time (y + D.height w s y • w.val,w) = s) ∧
      ∀ Q : Matrix3, Qᵀ * Q = 1 → euclideanOperator Q (axis 2) = w.val →
        ∀ (T : WithTop ℝ) (v : Incoming (rotate Q D.auxMetric) (rotate Q D.auxSecond) T),
          ((2:ℝ) : WithTop ℝ) < T ∧ ∀ s ∈ Icc (-2:ℝ) 2, ∀ y : Ambient, ⟪y,w.val⟫ = 0 →
            v.solution.f (s,EntireGraph.foot Q y) = D.height w s y) ∧
    ((∀ w, ∀ x ∈ D.strip w,
        D.U (x,w) = ⟪x,w.val⟫ + P.spatial.φ x * (D.time (x,w) - ⟪x,w.val⟫)) ∧
      (∀ w, ∀ x ∉ D.strip w, D.U (x,w) = ⟪x,w.val⟫) ∧
      ContMDiff I 𝓘(ℝ,ℝ) ∞ D.U ∧ (D.ε = 0 → ∀ x w, D.U (x,w) = ⟪x,w.val⟫)) ∧
    ((∀ x w, D.phase minus (x,w) = D.U (x,w) ∧ D.phase plus (x,w) = -D.U (x,-w)) ∧
      ∀ σ : Sign, (∀ x w, 1/2 ≤ Dx (D.phase σ) w x w.val) ∧ ChartBounds (D.phase σ) 2 ∧
        SignedChart.MetricBounds D.g₀ (D.phase σ) 2 ∧
        ∀ w x, 0 < D.speed σ w x ∧ D.normalDerivative σ w x = -σ.val * D.speed σ w x) ∧
    (ENNReal.ofReal D.d =
      ∑ α : Weighted.JetIndex 2, eLpNorm (fun x => (1 + ‖x‖) ^
        ((Weighted.degree α.val : ℝ) - (-1/2) - 3/2) •
          Weighted.derivative ⊤ α.val (fun x => D.g₀ x - 1) x) 2 volume +
      ∑ α : Weighted.JetIndex 1, eLpNorm (fun x => (1 + ‖x‖) ^
        ((Weighted.degree α.val : ℝ) - (-3/2) - 3/2) •
          Weighted.derivative ⊤ α.val D.k₀ x) 2 volume) :=
  ⟨⟨D.size_mem.1,D.pairs,D.prepared⟩,
    fun w => ⟨D.strip_eq w,(D.core_strip w).1,(D.core_strip w).2,
      fun _ hs _ hy => D.time_graph w hs hy,fun _ hQ hw _ v => D.height_unique hQ w hw v⟩,
    ⟨fun w _ hx => D.U_strip w hx,fun w _ hx => D.U_off w hx,D.U_smooth,
      fun hz => (D.U_zero hz).1⟩,
    ⟨fun x w => ⟨D.phase_minus x w,D.phase_plus x w⟩,fun σ =>
      have h := D.phase_estimates σ
      ⟨h.2.1,h.2.2.2.2.1,h.2.2.2.2.2,fun w x =>
        ⟨(by positivity : (0:ℝ) < 3/(4*√2)).trans_le (D.speed_bounds σ w x).1,rfl⟩⟩⟩,
    D.ofReal_d.trans (D.weightedSize_sum 0)⟩

end PreparedInput
end Curvature.Terminal
