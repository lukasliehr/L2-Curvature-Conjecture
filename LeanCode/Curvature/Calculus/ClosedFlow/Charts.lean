import Curvature.Calculus.ClosedFlow.Terminal

/-!
# Comparing parameter charts on the full interval of existence

The flow at a fixed parameter is intrinsic. In any parameter chart,
adjoining a constant coordinate preserves exactly the times of
existence, including a possible endpoint. This identifies the
representative in overlapping charts.

See `st:fm094-1:closed-flow`.
-/

open Filter Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Calculus.ClosedFlow
open Optical

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace P]
    {a b s r : ℝ} {O : Set E} {V : ℝ × E × P → E} {x : E}

def paramDomain (a b : ℝ) (O : Set E) (V : ℝ × E × P → E) (s : ℝ) :
    Set (ℝ × E × P) :=
  {z | z.1 ∈ times a b O (parameterField V z.2.2) s z.2.1}

def paramEval (a b : ℝ) (O : Set E) (V : ℝ × E × P → E) (s : ℝ) (z : ℝ × E × P) :=
  eval a b O (parameterField V z.2.2) s (z.1,z.2.1)

def chartField (V : ℝ × E × P → E) (e : OpenPartialHomeomorph P H) (z : ℝ × E × H) :=
  V (z.1,z.2.1,e.symm z.2.2)

variable [ChartedSpace H P]

/-- Joint smoothness, with within-derivatives at the time faces, in
local charts of the parameter space. -/
def Regular (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H P]
    (a b : ℝ) (O : Set E) (V : ℝ × E × P → E) : Prop :=
  ∀ p : P, ContDiffOn ℝ ∞ (chartField V (chartAt H p))
    (Icc a b ×ˢ O ×ˢ (chartAt H p).target)

theorem Regular.fixed (hv : Regular H a b O V) (p : P) :
    ContDiffOn ℝ ∞ (parameterField V p) (Icc a b ×ˢ O) := by
  let e := chartAt H p
  have hp : p ∈ e.source := mem_chart_source _ _
  let L : ℝ × E → ℝ × E × H := fun z => (z.1,z.2,e p)
  have hc : ContDiffOn ℝ ∞ L (Icc a b ×ˢ O) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const)
  refine ((hv p).comp hc (fun _ hz => ⟨hz.1,hz.2,e.map_source hp⟩)).congr ?_
  intro z _
  change V (z.1,z.2,p) = V (z.1,z.2,e.symm (e p))
  rw [e.left_inv hp]

local notation "S" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, H))

theorem regular_of_contMDiffOn [IsManifold 𝓘(ℝ, H) ∞ P]
    (hv : ContMDiffOn S 𝓘(ℝ, E) ∞ V (Icc a b ×ˢ O ×ˢ univ)) :
    Regular H a b O V := by
  intro p
  let e := chartAt H p
  have hg : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, H) ∞ e.symm e.target := contMDiffOn_chart_symm
  let L : ℝ × E × H → ℝ × E × P := fun z => (z.1,z.2.1,e.symm z.2.2)
  have hc : ContMDiffOn 𝓘(ℝ, ℝ × E × H) S ∞ L (Icc a b ×ˢ O ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn.prodMk
        (hg.comp (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn
          (fun _ hz => hz.2.2)))
  exact (hv.comp hc (fun _ hz => ⟨hz.1,hz.2.1,trivial⟩)).contDiffOn

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    (hab : a < b) (ho : IsOpen O) (hv : Regular H a b O V) (hs : s ∈ Icc a b)

include hab ho hv hs

/-- At every time of existence in a chart, both evaluations agree
and the added coordinate has its original value. -/
theorem chart_comparison (p : P) {y : H} (hy : y ∈ (chartAt H p).target) (x : E) :
    let e := chartAt H p
    let W := augmented (chartField V e)
    let T := times a b O (parameterField V (e.symm y)) s x
    T = times a b (O ×ˢ e.target) W s (x,y) ∧
    ∀ r ∈ T, eval a b (O ×ˢ e.target) W s (r,x,y) =
      (paramEval a b O V s (r,x,e.symm y),y) := by
  let e := chartAt H p
  let W := augmented (chartField V e)
  let A := O ×ˢ e.target
  let T := times a b O (parameterField V (e.symm y)) s x
  let J := times a b A W s (x,y)
  let f := path a b O (parameterField V (e.symm y)) s x
  let g := path a b A W s (x,y)
  have hw : ContDiffOn ℝ ∞ W (Icc a b ×ˢ A) := (hv p).prodMk contDiffOn_const
  have hx₁ (r) (hr : r ∈ T) : x ∈ O := (initial_mem hr.2).2
  have hx₂ (r) (hr : r ∈ J) : x ∈ O := (initial_mem hr.2).2.1
  by_cases hx : x ∈ O
  · have hm := maximal hab ho (hv.fixed (e.symm y)) hs hx
    have hn := maximal hab (ho.prod e.open_target) hw hs (show (x,y) ∈ A from ⟨hx,hy⟩)
    have h₁ : Solution (Icc a b ×ˢ A) W T (fun r => (f r,y)) :=
      ⟨hm.solution.nonempty,hm.solution.interval,hm.solution.cont.prodMk continuousOn_const,
        fun r hr => ⟨(hm.solution.graph r hr).1,(hm.solution.graph r hr).2,hy⟩,
        fun _ r hr => (hm.solution.hasDerivWithinAt r hr).prodMk
          (hasDerivAt_const r y).hasDerivWithinAt⟩
    have h₂ : Solution (Icc a b ×ˢ O) (parameterField V (e.symm y)) J (fun r => (g r).1) :=
      ⟨hn.solution.nonempty,hn.solution.interval,hn.solution.cont.fst,
        fun r hr => ⟨(hn.solution.graph r hr).1,(hn.solution.graph r hr).2.1⟩,
        fun _ => parameter_derivative hn.solution hn.initial.1 (congrArg Prod.snd hn.initial.2)⟩
    have h := hn.extendsAll h₁ hm.initial.1 (Prod.ext hm.initial.2 rfl)
    exact ⟨Subset.antisymm h.1 (hm.extendsAll h₂ hn.initial.1
      (congrArg Prod.fst hn.initial.2)).1,fun _ hr => h.2 hr⟩
  exact ⟨Set.ext fun r => iff_of_false (fun hr => hx (hx₁ r hr)) (fun hr => hx (hx₂ r hr)),
    fun r hr => False.elim (hx (hx₁ r hr))⟩

end Curvature.Calculus.ClosedFlow
