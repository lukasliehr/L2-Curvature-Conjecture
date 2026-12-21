import Curvature.WaveAtlas.WaveChart.Restriction
import Curvature.WaveAtlas.Product.Initial

/-!
# Vacuum and geometric estimates on the restricted product

Part (W2) in `st:a15-collar:wave`. Compare the metric on the
full product, then restrict and enlarge the common constant.
No extremum over the family is used.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
open TopologicalSpace
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
open NormalFoliation (Data)
open Weighted (exterior)
local notation "R₁" => 𝓘(ℝ,ℝ)

namespace WaveChart

variable {p : CollarParameters} {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {R Λ M T J : ℝ} {N : ℕ} {L : Layout Y p.r R N}
    {E : Layout Y p.r p.R p.N} {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B}
    {C : Cutoffs L} {Q : PatchFamily P C T J} {α : A}

variable (H : Q.Product p.a p.a_mem.1 α)

theorem restricted_vacuum : (restrict p H.d).smooth.Vacuum :=
  fun q => (transport p H.d).vacuum (restrict p H.d).smooth H.d.smooth
    (mem_univ q) BoundarylessManifold.isInteriorPoint (H.vacuum _)

theorem restricted_wave (q : p.interval × Y) :
    (restrict p H.d).smooth.wave (fun z => z.1.val) q = 0 :=
  ((transport p H.d).wave (restrict p H.d).smooth H.d.smooth (mem_univ q)
    BoundarylessManifold.isInteriorPoint isOpen_univ (mem_univ _)
    (clock_smooth (a := p.a) (Y := Y)).contMDiffOn).trans (H.harmonic _)

theorem restricted_second : (restrict p H.d).second 0 = P.k α :=
  (second_eq p H.d p.origin.property).trans H.second

theorem product_bounds (hT : 2*p.a < T)
    (hL : 2*Λ ≤ p.Λ) (hK : Forms.K₂ (2*Λ) J ≤ p.Λ) (hC : Forms.C₂ (2*Λ) J ≤ p.Λ)
    (s : p.interval) (x : Y) :
    (restrict p H.d).lapseValue (s,x) ∈ Icc p.Λ⁻¹ p.Λ ∧
    CollarProduct.secondLength (p := p) (D := P.datum α) (restrict p H.d) s x ≤ p.Λ ∧
    ∀ v : TangentSpace S x,
      Real.exp (-(p.Λ * |s.val|)) * P.g α x v v ≤ (restrict p H.d).h s x v v ∧
      (restrict p H.d).h s x v v ≤ Real.exp (p.Λ * |s.val|) * P.g α x v v := by
  let t := timeMap p s
  have hw (q : OpenSlab p.a Y) : Nonempty (Compare.Model H.d (2*Λ) J q) := by
    obtain ⟨i,hi⟩ := L.U_cover q.2
    exact ⟨H.representation.model hT q i hi⟩
  obtain ⟨hl,hk,hb⟩ := Compare.comparison H.d (by simp [Harmonic.X])
    (center p.a_mem.1).property hw t x
  have hpos : 0 < 2*Λ := by linarith [P.lower]
  refine ⟨⟨((inv_le_inv₀ (hpos.trans_le hL) hpos).mpr hL).trans hl.1,
    hl.2.trans hL⟩,?_,fun v => ?_⟩
  · erw [CollarProduct.secondLength,second_eq p H.d s.property]
    exact hk.trans hK
  · have hh := hb v
    rw [H.first] at hh
    have hn : 0 ≤ P.g α x v v := by
      by_cases he : v = 0
      · simp [he]
      exact ((P.metric α).positive x v he).le
    have he := mul_le_mul_of_nonneg_right hC (abs_nonneg s.val)
    exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg he)) hn).trans hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hn)⟩

end WaveChart
end Curvature.WaveAtlas
