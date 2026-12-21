import Curvature.WaveAtlas.WaveChart.Restriction

/-!
# Restriction of an assigned chart to its working labels

Use the original assignment for the extended normal product and
the real coordinate restriction of the time interval. The domain
calculation is valid on every working set, including the end.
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

variable (D : Assignments L E) (Q : PatchFamily P C T J) (α : A) (k : D.Label)
    {U : Set Y} (ho : IsOpen U) (hT : 2*p.a < T) (hs : U ⊆ D.domain k)

def coordinate (k : D.Label) {U : Set Y} (ho : IsOpen U) :
    OpenPartialHomeomorph (p.interval × Y) (ℝ × X) :=
  (((widen p Y).trans (D.chart Q p.a p.a_mem.1 α k)).restrOpen
    {q | q.2 ∈ U} (ho.preimage continuous_snd)).transHomeomorph spacetime.symm.toHomeomorph

theorem coordinate_val (q : p.interval × Y) :
    coordinate D Q α k ho q = spacetime.symm (D.chart Q p.a p.a_mem.1 α k (widen p Y q)) := rfl

theorem coordinate_time (q : p.interval × Y) :
    (coordinate D Q α k ho q).1 = q.1.val :=
  D.chart_time Q p.a_mem.1 α k (widen p Y q)

include hs in
theorem coordinate_label (q : p.interval × Y) (hq : q.2 ∈ U) :
    (coordinate D Q α k ho q).2 = D.Ymap Q α k (q.1.val,D.ψ k q.2) := by
  rw [coordinate_val,D.chart_apply Q p.a_mem.1 α k (widen p Y q) (hs hq),
    Einstein.spacetime_symm,Einstein.spacePart_point]
  rfl

include hs hT in
theorem coordinate_source :
    (coordinate D Q α k ho).source = univ ×ˢ U := by
  change ((widen p Y).source ∩ (widen p Y) ⁻¹' (D.chart Q p.a p.a_mem.1 α k).source) ∩
    {q | q.2 ∈ U} = _
  rw [widen_source,D.chart_source Q p.a_mem.1 hT,univ_inter]
  exact Set.ext fun q => ⟨fun h => ⟨trivial,h.2⟩,fun h => ⟨hs h.2,h.2⟩⟩

theorem coordinate_smooth : ContMDiffOn A₄ A₄ ∞ (coordinate D Q α k ho)
    (coordinate D Q α k ho).source := by
  let V := (coordinate D Q α k ho).source
  have hh : MapsTo (widen p Y) V (D.chart Q p.a p.a_mem.1 α k).source :=
    fun _ h => h.1.2
  exact spacetime.symm.contDiff.contMDiff.comp_contMDiffOn
    ((D.chart_smooth Q p.a_mem.1 α k).comp widen_smooth.contMDiffOn hh)

theorem coordinate_inverse_smooth : ContMDiffOn A₄ A₄ ∞ (coordinate D Q α k ho).symm
    (coordinate D Q α k ho).target := by
  let V := (coordinate D Q α k ho).target
  let e := D.chart Q p.a p.a_mem.1 α k
  have hh : MapsTo spacetime V e.target := fun _ h => h.1.1
  have hm : MapsTo (e.symm ∘ spacetime) V (widen p Y).target := fun _ h => h.1.2
  exact widen_inverse.comp ((D.chart_inverse_smooth Q p.a_mem.1 α k).comp
    spacetime.contDiff.contMDiff.contMDiffOn hh) hm

theorem coordinate_atlas :
    coordinate D Q α k ho ∈ maximalAtlas A₄ ∞ (p.interval × Y) :=
  (mem_maximalAtlas_iff_contMDiffOn _).mpr
    ⟨coordinate_smooth D Q α k ho,coordinate_inverse_smooth D Q α k ho⟩

theorem coordinate_mdiff {q : p.interval × Y} (hq : q ∈ (coordinate D Q α k ho).source) :
    MDifferentiableAt A₄ S (fun z => (coordinate D Q α k ho z).2) q := by
  let f := ContinuousLinearMap.snd ℝ ℝ X
  have hh : MDifferentiableAt A₄ S f (coordinate D Q α k ho q) :=
    f.differentiableAt.mdifferentiableAt
  exact hh.comp q ((coordinate_smooth D Q α k ho).contMDiffAt
    ((coordinate D Q α k ho).open_source.mem_nhds hq) |>.mdifferentiableAt (by simp))

end WaveChart
end Curvature.WaveAtlas
