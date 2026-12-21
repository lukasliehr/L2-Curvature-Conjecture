import Curvature.Registration.Strip.Match
import Curvature.Registration.TerminalMargin.Slices
import Curvature.Registration.TerminalMargin.Flow

/-!
# Retained columns over the physical lower cap

Lemma 125.11 (`st:fd188-1:strip`). Use the enlarged graph given
by terminal comparison. The strict radius margin gives smoothness and
the two strict height inequalities on an open neighbourhood of the
closed comparison ball.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open TerminalMargin (graph)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)
variable {K v₀ η : ℝ} (W : StripWindow K v₀) (p : FamilyParameters)
    (B : SignedWitness true p.M η) (q : W.Original W.b) (ψ : StripCap W B.R)

structure StripPlacement where
  size : η ∈ Ioc (0:ℝ) p.ηg
  short : W.d ≤ p.c
  chart : StripPatch W p B.R q ψ
  physical : W.ShiftedBounds η
  cover : ∀ x ∈ closedBall (0:X) (p.R₀+p.θ), B.R.ι x ∈ ψ.target
  L : TerminalMargin (chart.matched size.1 physical cover)

namespace StripPlacement
variable {W p B q ψ} (Z : StripPlacement W p B q ψ)
    {x : X} {z : Model}

abbrev params := p.terminal W.d_pos Z.size.1
abbrev data := Z.chart.matched Z.size.1 Z.physical Z.cover
abbrev h (x : X) := Z.L.h (Z.params.b₀,x)

theorem bottom : Z.params.b₀ = -W.d := Z.L.bottom

theorem retained : p.R₂ < Z.params.r₀ Z.params.b₀ := by
  rw [CapParameters.r₀,Z.bottom,mul_neg,← sub_eq_add_neg]
  exact (p.transport_bounds W.d_pos Z.short).1

theorem top_radius : p.R₂ < Z.params.R := by
  change p.R₂ < p.R₀ + p.θ/2
  exact p.radii.2.2.2.2.2.1.trans (lt_add_of_pos_right _ (half_pos p.α_pos))

theorem above (hx : ‖x‖ < p.R₂) {s : ℝ} (hs : s ∈ Icc Z.params.b₀ 0) :
    (s,x) ∈ Z.params.Eplus Z.params.b₀ :=
  Z.params.retained_large (hx.trans Z.retained).le hs

theorem start (hx : ‖x‖ < p.R₂) : (Z.params.b₀,x) ∈ Z.params.Eplus Z.params.b₀ :=
  Z.above hx (left_mem_Icc.mpr Z.params.b₀_neg.le)

theorem finish (hx : ‖x‖ < p.R₂) : (0,x) ∈ Z.params.Eplus Z.params.b₀ :=
  Z.above hx (right_mem_Icc.mpr Z.params.b₀_neg.le)

theorem regular : ∃ U : Set X, IsOpen U ∧ closedBall 0 p.R₂ ⊆ U ∧
    ContDiffOn ℝ ∞ Z.h U ∧ ∀ x ∈ U, Z.h x ∈ Ioo (-(FamilyParameters.C * W.d)) 0 := by
  let a := Z.params.b₀
  refine ⟨ball 0 (Z.params.r₀ a),isOpen_ball,closedBall_subset_ball Z.retained,?_,?_⟩
  · apply (Z.L.height_smooth (left_mem_Icc.mpr Z.params.b₀_neg.le)).mono
    exact ball_subset_ball (by unfold CapParameters.r₀ CapParameters.r CapParameters.R
                               linarith [Z.params.theta_pos])
  · intro y hy
    have H := Z.L.columns.lower (mem_ball_zero_iff.mp hy).le
    refine ⟨lt_of_lt_of_le ?_ H.1,H.2⟩
    rw [Z.bottom,FamilyParameters.C]
    linarith [W.d_pos]

theorem slope (hx : ‖x‖ < p.R₂) : ‖fderiv ℝ Z.h x‖ ≤ p.C₀ := by
  have H := Z.L.boost _ (Z.start hx)
  refine (Z.L.slope (Z.start hx)).trans ?_
  have h : Real.sqrt (Boost.value A A W.metric B.R.g W.clock B.R.τ Z.L.Φ
      (Z.L.P (Z.params.b₀,x)) - 1) ≤ 1/2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  change 5 * Real.sqrt p.A * _ ≤ 3 * Real.sqrt p.A
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by linarith [Real.sqrt_nonneg p.A])

theorem strip_mem (hz : z ∈ p.strip Z.h) : z ∈ TerminalMargin.strip Z.params Z.L.h :=
  ⟨(hz.1.trans Z.retained).le,hz.2⟩

theorem inv_mem (hz : z ∈ p.strip Z.h) : Z.L.inv z ∈ Z.params.Eplus Z.params.b₀ :=
  Z.L.subset (Z.L.contains (Z.L.inverse_right (Z.strip_mem hz)).1)

theorem inv_graph (hx : ‖x‖ < p.R₂) : Z.L.inv (Z.h x,x) = (Z.params.b₀,x) :=
  Z.L.inverse_left (Z.L.contains (Z.params.retained (hx.trans Z.retained).le
    (left_mem_Icc.mpr Z.params.b₀_neg.le)))

theorem inv_cap (hx : ‖x‖ < p.R₂) : Z.L.inv (0,x) = (0,x) := by
  have he : graph Z.L.h (0,x) = (0,x) :=
    Prod.ext (Z.L.columns.retained_top (hx.trans Z.retained).le) rfl
  exact (congrArg Z.L.inv he.symm).trans
    (Z.L.inverse_left (Z.L.contains (Z.params.retained (hx.trans Z.retained).le
      (right_mem_Icc.mpr Z.params.b₀_neg.le))))

abbrev Φ := Z.L.P ∘ Z.L.inv

theorem smooth : ContMDiffOn D₄ A ∞ Z.Φ (p.strip Z.h) :=
  Z.L.smooth.comp (contMDiffOn_iff_contDiffOn.mpr
    (Z.L.columns.inverse_smooth.mono (fun _ hz =>
      Z.L.columns.strip_subset (Z.strip_mem hz)))) (fun _ hz => Z.inv_mem hz)

theorem on_graph (hx : ‖x‖ < p.R₂) : Z.Φ (Z.h x,x) = Z.L.P (Z.params.b₀,x) := by
  rw [Φ,Function.comp_apply,Z.inv_graph hx]

theorem on_cap (hx : ‖x‖ < p.R₂) : Z.Φ (0,x) = Z.L.P (0,x) := by
  rw [Φ,Function.comp_apply,Z.inv_cap hx]

end StripPlacement
end Curvature.Registration
