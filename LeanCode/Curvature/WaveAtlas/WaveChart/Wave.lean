import Curvature.WaveAtlas.WaveChart.Domains

/-!
# The clock, spatial wave equation and initial derivative

Each restricted chart inherits the spatial scalar equations by
local metric transport from the larger time interval. The fixed
label curve gives its product-time derivative at zero.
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

variable (D : Assignments L E) (H : Q.Product p.a p.a_mem.1 α)
    (k : D.Label) {U : Set Y} (ho : IsOpen U) (hT : 2*p.a < T)
    (hc : Flow.c Λ*T ≤ p.r/32) (hs : U ⊆ D.domain k)

include hT hc hs H in
theorem coordinate_harmonic (q : p.interval × Y) (hq : q.2 ∈ U) (i : Fin 3) :
    (restrict p H.d).smooth.wave (fun z => (coordinate D Q α k ho z).2 i) q = 0 := by
  let e := D.chart Q p.a p.a_mem.1 α k
  let f := fun z => e z i.succ
  have hh : ContMDiffOn A₄ R₁ ∞ f e.source :=
    (EuclideanSpace.proj (𝕜 := ℝ) i.succ).contDiff.contMDiff.comp_contMDiffOn
      (D.chart_smooth Q p.a_mem.1 α k)
  have he : widen p Y q ∈ e.source := (D.chart_source Q p.a_mem.1 hT α k).ge (hs hq)
  have hw := (transport p H.d).wave (restrict p H.d).smooth H.d.smooth (mem_univ q)
    BoundarylessManifold.isInteriorPoint e.open_source he hh
  exact hw.trans (D.harmonic Q p.a_mem.1 hT hc α k H.representation
    (widen p Y q) (hs hq) i.succ)

include hs hT in
theorem coordinate_velocity {x : Y} (hx : x ∈ U) :
    mfderiv A₄ S (fun z => (coordinate D Q α k ho z).2)
      (p.origin,x) (NormalFoliation.Data.timeField X (p.origin,x)) = 0 := by
  let c := fun s : p.interval => (s,x)
  let f := fun z => (coordinate D Q α k ho z).2
  have hq : (p.origin,x) ∈ (coordinate D Q α k ho).source :=
    (coordinate_source D Q α k ho hT hs).ge ⟨trivial,hx⟩
  have hf : MDifferentiableAt A₄ S f (c p.origin) := coordinate_mdiff D Q α k ho hq
  have hd : ContMDiff R₁ A₄ ∞ c := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have ht : mfderiv R₁ A₄ c p.origin (1:ℝ) =
      NormalFoliation.Data.timeField X (p.origin,x) := by
    change mfderiv R₁ A₄ (fun s : p.interval => (s,x)) p.origin (1:ℝ) = _
    erw [modelWithCornersSelf_prod,
      mfderiv_prod_left (I := R₁) (I' := S) (x₀ := p.origin) (y₀ := x)]
    rfl
  have hh := mfderiv_comp_apply p.origin hf (hd.mdifferentiable (by simp) p.origin) (1:ℝ)
  rw [ht] at hh
  let g := fun t : ℝ => D.Ymap Q α k (t,D.ψ k x)
  have he : f ∘ c = g ∘ (Subtype.val : p.interval → ℝ) := funext fun s =>
    coordinate_label D Q α k ho hs (s,x) hx
  have hg : HasDerivAt g 0 p.origin.val := D.velocity Q α k (D.ψ k x)
  have hi := (contMDiff_subtype_val (I := R₁) (U := p.interval)
    (n := ∞) p.origin).mdifferentiableAt (by simp)
  rw [he,mfderiv_comp_apply _ hg.differentiableAt.mdifferentiableAt hi,
    mfderiv_eq_fderiv,hg.hasFDerivAt.fderiv] at hh
  have hz (r : ℝ) : ContinuousLinearMap.toSpanSingleton ℝ (0:X) r = 0 := by simp
  exact hh.symm.trans (hz (mfderiv R₁ R₁ Subtype.val p.origin (1:ℝ)))

def entryMap (D : Assignments L E) (H : Q.Product p.a p.a_mem.1 α)
    (k : D.Label) {U : Set Y} (ho : IsOpen U) (hT : 2*p.a < T)
    (hc : Flow.c Λ*T ≤ p.r/32) (hs : U ⊆ D.domain k) :
    WaveMap (p := p) (D := P.datum α) (restrict p H.d) (D.ψ k) U where
  e := coordinate (Y := Y) D Q α k ho
  source := coordinate_source (Y := Y) D Q α k ho hT hs
  atlas := coordinate_atlas (Y := Y) D Q α k ho
  time q _ := coordinate_time D Q α k ho q
  harmonic i q hq := coordinate_harmonic D H k ho hT hc hs q
    ((coordinate_source D Q α k ho hT hs).le hq).2 i
  initial x hx := (coordinate_label D Q α k ho hs (p.origin,x) hx).trans (D.zero Q α k _)
  velocity _ hx := coordinate_velocity (Q := Q) (α := α) (Y := Y) D k ho hT hs hx

end WaveChart
end Curvature.WaveAtlas
