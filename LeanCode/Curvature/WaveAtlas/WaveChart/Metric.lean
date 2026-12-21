import Curvature.WaveAtlas.WaveChart.Wave

/-!
# Metric components in each restricted wave chart

The assigned translated wave metric agrees with the coefficients
of the product computed in the actual wave chart. In particular
there is no change in which coordinates are fixed in time derivatives.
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

theorem metric_of_pull {p : CollarParameters} {D : MaximalData}
    {d : Data (E := X) p.interval D.M} {ψ : OpenPartialHomeomorph D.M X} {U : Set D.M}
    (w : WaveMap d ψ U) {G : Einstein.X → Sym 4}
    (hp : ∀ q, ∀ hq : q ∈ w.e.source, ∀ u v, d.metric q u v =
      Einstein.metric G (spacetime (w.e q))
        (spacetime (Curvature.Atlas.differential w.atlas hq u))
        (spacetime (Curvature.Atlas.differential w.atlas hq v))) :
    EqOn w.G G w.target := by
  intro z hz
  obtain ⟨q,hq,he⟩ := w.e.surjOn (show spacetime.symm z ∈ w.e.target from hz)
  have he' : spacetime (w.e q) = z := by rw [he,spacetime.apply_symm_apply]
  apply Subtype.ext
  ext i j
  rw [w.G_apply,WaveMap.entry,← he,Curvature.Atlas.coefficients_apply w.atlas hq,
    hp q hq]
  simp only [ContinuousLinearEquiv.apply_symm_apply,he',Einstein.metric_axis]

variable {p : CollarParameters} {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {R Λ M T J : ℝ} {N : ℕ} {L : Layout Y p.r R N}
    {E : Layout Y p.r p.R p.N} {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B}
    {C : Cutoffs L} {Q : PatchFamily P C T J} {α : A}

variable (D : Assignments L E) (H : Q.Product p.a p.a_mem.1 α)
    (k : D.Label) {U : Set Y} (ho : IsOpen U) (hT : 2*p.a < T)
    (hc : Flow.c Λ*T ≤ p.r/32) (hs : U ⊆ D.domain k)

include hT hs in
theorem coordinate_pull (q : p.interval × Y) (hq : q ∈ (coordinate D Q α k ho).source)
    (u v : TangentSpace A₄ q) :
    (restrict p H.d).metric q u v =
      metric (D.G Q α k) (spacetime (coordinate D Q α k ho q))
        (spacetime (Curvature.Atlas.differential (coordinate_atlas D Q α k ho) hq u))
        (spacetime (Curvature.Atlas.differential (coordinate_atlas D Q α k ho) hq v)) := by
  let e := coordinate D Q α k ho
  let F := D.chart Q p.a p.a_mem.1 α k
  let m := widen p Y
  have hm : (m q).2 ∈ D.domain k := hs ((coordinate_source D Q α k ho hT hs).le hq).2
  have he : spacetime ∘ e = F ∘ m := funext fun _ => spacetime.apply_symm_apply _
  have hx : m q ∈ F.source := (D.chart_source Q p.a_mem.1 hT α k).ge hm
  have hf : MDifferentiableAt A₄ D₄ F (m q) :=
    ((D.chart_smooth Q p.a_mem.1 α k).contMDiffAt (F.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hh : MDifferentiableAt A₄ A₄ e q :=
    (contMDiffAt_of_mem_maximalAtlas (coordinate_atlas D Q α k ho) hq).mdifferentiableAt (by simp)
  have hv (w : TangentSpace A₄ q) :
      spacetime (Curvature.Atlas.differential (coordinate_atlas D Q α k ho) hq w) =
        mvfderiv A₄ F (m q) (mfderiv A₄ A₄ m q w) := by
    have H' := mfderiv_comp_apply q (show MDifferentiableAt A₄ D₄ spacetime (e q) from
      spacetime.differentiableAt.mdifferentiableAt) hh w
    rw [he,mfderiv_comp_apply q hf (widen_smooth.mdifferentiable (by simp) q),
      mfderiv_eq_fderiv,spacetime.fderiv] at H'
    exact H'.symm
  have hz : spacetime (coordinate D Q α k ho q) = F (m q) := congrFun he q
  rw [hz,hv,hv]
  exact ((transport p H.d).metric _ (mem_univ _) u v).trans
    (D.pull Q p.a_mem.1 hT α k H.representation _ hm _ _)

theorem entry_agrees :
    EqOn (entryMap D H k ho hT hc hs).G (D.G Q α k) (entryMap D H k ho hT hc hs).target := by
  apply metric_of_pull
  exact coordinate_pull D H k ho hT hs

theorem entry_target {z : Einstein.X} (hz : z ∈ (entryMap D H k ho hT hc hs).target) :
    z ∈ (D.chart Q p.a p.a_mem.1 α k).target := by
  have hh : spacetime (spacetime.symm z) ∈ (D.chart Q p.a p.a_mem.1 α k).target := hz.1.1
  rwa [spacetime.apply_symm_apply] at hh

theorem entry_region (hL : 2*Λ ≤ p.Λ) :
    MapsTo (entryMap D H k ho hT hc hs).G (entryMap D H k ho hT hc hs).target
      (Einstein.canonicalSet p.Λ) := by
  intro z hz
  rw [entry_agrees D H k ho hT hc hs hz]
  exact Einstein.canonicalSet_mono (by linarith [P.lower]) hL
    (D.metric_region Q α k (D.target_slab Q p.a_mem.1 hT α k
      (entry_target D H k ho hT hc hs hz)))

end WaveChart
end Curvature.WaveAtlas
