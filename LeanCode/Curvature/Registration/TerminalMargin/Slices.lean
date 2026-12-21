import Curvature.Registration.TerminalMargin.Basic

/-!
# Real time and intrinsic slice estimates through both faces

For `st:registration:comparison-margin:terminal`, the ambient
differential of P in a spatial direction computes the differential
of the fixed-time immersion, also on the two caps.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.TerminalMargin
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    {d : MatchedData p I g J t F γ I' g' J' τ}

local notation "T" => 𝓘(ℝ,Model)

variable (L : TerminalMargin d) {x : X} {z : Model}

variable {s : ℝ}

theorem graph_bounds (hz : z ∈ L.D) :
    Boost.value I I' g g' t τ L.Φ (L.P z) ∈ Icc 1 (5/4) ∧
    L.h z ∈ Ioc (-1) 0 ∧ fderivWithin ℝ L.h (p.Eplus p.b₀) z (1,0) ∈ Ioc 0 3 := by
  have hm := L.subset (L.contains hz)
  exact ⟨⟨(L.estimates z hm).lower,L.boost z hm⟩,⟨lt_of_lt_of_le (by norm_num)
    (L.height z hm).1,(L.height z hm).2⟩,L.columns.vertical z hm⟩

private theorem fixed {s : ℝ} (hs : s ∈ Icc p.b₀ 0) :
    MapsTo (fun y : X => (s,y)) (ball 0 (p.r s)) (p.Eplus p.b₀) :=
  fun _ hy => ⟨hs,mem_ball_zero_iff.mp hy⟩

theorem height_smooth (hs : s ∈ Icc p.b₀ 0) :
    ContDiffOn ℝ ∞ (fun y : X => L.h (s,y)) (ball 0 (p.r s)) :=
  L.columns.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fixed hs)

theorem slice_smooth (hs : s ∈ Icc p.b₀ 0) :
    ContMDiffOn S I ∞ (fun y : X => L.P (s,y)) (ball 0 (p.r s)) :=
  L.smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (fixed hs)

theorem slope (hz : (s,x) ∈ p.Eplus p.b₀) :
    ‖fderiv ℝ (fun y => L.h (s,y)) x‖ ≤
      5 * Real.sqrt p.M * Real.sqrt (Boost.value I I' g g' t τ L.Φ (L.P (s,x))-1) := by
  have he : ∀ᶠ y in 𝓝 x, (s,y) ∈ p.Eplus p.b₀ :=
    (isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hz.2)).mono
      (fun _ hy => fixed hz.1 hy)
  have hc := (L.columns.smooth.differentiableOn (by simp) _ hz).hasFDerivWithinAt
    |>.comp_hasFDerivAt x (hasFDerivAt_prodMk_right s x) he
  change ‖fderiv ℝ (L.h ∘ fun y => (s,y)) x‖ ≤ _
  rw [hc.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Real.norm_eq_abs]
  exact (L.estimates _ hz).slope v

theorem slice_derivative (hz : (s,x) ∈ p.Eplus p.b₀) (v : X) :
    mfderiv S I (fun y => L.P (s,y)) x v =
      mfderivWithin T I L.P (p.Eplus p.b₀) (s,x) (0,v) := by
  have hx : x ∈ ball (0:X) (p.r s) := mem_ball_zero_iff.mpr hz.2
  have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) s x
  have h := mfderivWithin_comp (f := fun y => (s,y)) x
    ((L.smooth _ hz).mdifferentiableWithinAt (by simp))
    hi.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    (fixed hz.1) (isOpen_ball.uniqueMDiffOn x hx)
  rw [mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hx),
    mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hx),mfderiv_eq_fderiv,hi.fderiv] at h
  exact DFunLike.congr_fun h v

theorem slice_metric (hz : (s,x) ∈ p.Eplus p.b₀) (v : X) :
    let w := mfderiv S I (fun y => L.P (s,y)) x v
    p.G⁻¹ * ‖v‖^2 ≤ g (L.P (s,x)) w w ∧ g (L.P (s,x)) w w ≤ p.G * ‖v‖^2 := by
  dsimp only
  rw [L.slice_derivative hz]
  obtain ⟨hl,hu⟩ := (L.estimates _ hz).metric v
  exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right
    (by unfold CapParameters.G; linarith [p.one_le]) (sq_nonneg _))⟩

end Curvature.Registration.TerminalMargin
