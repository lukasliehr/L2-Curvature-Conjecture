import Curvature.Measure.Coarea.Regular
import Curvature.Optical.PhaseSlab.Basic

/-!
# The phase as a regular function on every slice

For the measures of `st:fm136-1:optical-slab`. Jointly smooth functions of the point and the angle
are jointly continuous up to the included endpoints. At a fixed time and angle the phase is a
regular function on the whole slice, and the inverse length of its gradient is the null lapse `b`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)

section Continuity

variable {J : Time.Domain} {E M G A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {f : ℝ × M → A → F}

variable (J M) in
/-- The slab `J × Σ`. -/
def space : Set (ℝ × M) := J.carrier ×ˢ univ

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Smooth functions on the slab are continuous up to the included endpoints. -/
theorem smooth_continuousOn {h : ℝ × M → F} (hh : SmoothFunction J E h) :
    ContinuousOn h (space J M) := by
  rintro p ⟨hp,-⟩
  let χ := chartAt E p.2
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas _
  have hx : p.2 ∈ χ.source := mem_chart_source E p.2
  have hc : ContinuousAt (coords χ) p := continuousAt_fst.prodMk
    ((χ.continuousAt hx).comp continuousAt_snd)
  have hz : coords χ p ∈ region J χ := mem_region.mpr ⟨hp,χ.map_source hx⟩
  have hn : (univ : Set ℝ) ×ˢ χ.source ∈ 𝓝 p :=
    (isOpen_univ.prod χ.open_source).mem_nhds ⟨mem_univ _,hx⟩
  have hm : MapsTo (coords χ) (space J M ∩ univ ×ˢ χ.source) (region J χ) :=
    fun q hq => mem_region.mpr ⟨hq.1.1,χ.map_source hq.2.2⟩
  have h1 : ContinuousWithinAt (coord χ h ∘ coords χ) (space J M ∩ univ ×ˢ χ.source) p :=
    ((hh χ hχ).continuousOn _ hz).comp hc.continuousWithinAt hm
  refine ((h1.congr (fun q hq => (coord_apply hq.2.2 h).symm) (coord_apply hx h).symm)
    ).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hn)

variable [IsManifold 𝓘(ℝ,G) ∞ A]

/-- Jointly smooth functions are jointly continuous. -/
theorem joint_continuousOn (hf : P.JointFunction f) :
    ContinuousOn (Function.uncurry f) (space J M ×ˢ O) := by
  rintro ⟨p,θ⟩ ⟨⟨hp,-⟩,hθ⟩
  let χ := chartAt E p.2
  let ψ := chartAt G θ
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas _
  have hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas _
  have hx : p.2 ∈ χ.source := mem_chart_source E p.2
  have ha : θ ∈ ψ.source := mem_chart_source G θ
  let c (q : (ℝ × M) × A) : (ℝ × E) × G := (coords χ q.1,ψ q.2)
  have hc : ContinuousAt c (p,θ) := by
    have h1 : ContinuousAt (coords χ) p := continuousAt_fst.prodMk
      ((χ.continuousAt hx).comp continuousAt_snd)
    exact ContinuousAt.prodMk (ContinuousAt.comp (g := coords χ) (f := Prod.fst) (x := (p,θ))
      h1 continuousAt_fst) (ContinuousAt.comp (g := ψ) (f := Prod.snd) (x := (p,θ))
        (ψ.continuousAt ha) continuousAt_snd)
  let U : Set ((ℝ × M) × A) := (univ ×ˢ χ.source) ×ˢ ψ.source
  have hn : U ∈ 𝓝 (p,θ) := ((isOpen_univ.prod χ.open_source).prod ψ.open_source).mem_nhds
    ⟨⟨mem_univ _,hx⟩,ha⟩
  have hm : MapsTo c ((space J M ×ˢ O) ∩ U) (P.optics hχ hψ).R :=
    fun q hq => P.mem_chart hq.1.1.1 hq.2.1.2 ⟨hq.2.2,hq.1.2⟩
  have he {q : (ℝ × M) × A} (hq : q ∈ (space J M ×ˢ O) ∩ U) :
      Function.uncurry f q = (PositivePhase.functionIn χ ψ f ∘ c) q := by
    rw [Function.comp_apply,PositivePhase.functionIn,PositivePhase.base_coords hq.2.1.2]
    exact congrArg (f q.1) (ψ.left_inv hq.2.2).symm
  have h1 : ContinuousWithinAt (PositivePhase.functionIn χ ψ f ∘ c)
      ((space J M ×ˢ O) ∩ U) (p,θ) :=
    ContinuousWithinAt.comp (g := PositivePhase.functionIn χ ψ f) (f := c) (x := (p,θ))
      (t := (P.optics hχ hψ).R)
      ((hf χ hχ ψ hψ).continuousOn _ (P.mem_chart hp hx ⟨ha,hθ⟩)) hc.continuousWithinAt hm
  exact (h1.congr (fun q hq => he hq) (he ⟨⟨⟨hp,mem_univ _⟩,hθ⟩,⟨mem_univ _,hx⟩,ha⟩)
    ).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hn)

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem joint_u : P.JointFunction (fun p θ => P.u (p.1,p.2,θ)) :=
  fun _ hχ _ hψ => P.smooth_uIn hχ hψ

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem joint_b : P.JointFunction P.b := fun χ hχ ψ hψ => by
  refine (LocalOptics.smooth_b (P := P.optics hχ hψ)).congr fun q hq => ?_
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
  rw [PositivePhase.functionIn,PositivePhase.base_coords hx,ψ.left_inv hθ.1]
  exact (P.b_chart hχ hψ hp hx hθ).symm

/-- The phase is smooth on every slice. -/
theorem slice_smooth (P : PositivePhase D G O) {t : ℝ} {θ : A} (hθ : θ ∈ O)
    (ht : t ∈ J.carrier) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun x => P.u (t,x,θ)) := by
  intro x
  let χ := chartAt E x
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas _
  have h1 : ContDiffOn ℝ ∞ (fun y => coord χ (P.phase θ) (t,y)) χ.target :=
    (smooth_phase P hθ χ hχ).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y hy => ⟨⟨ht,mem_univ _⟩,mem_univ _,hy⟩
  have h2 : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞
      ((fun y => coord χ (P.phase θ) (t,y)) ∘ χ) χ.source :=
    h1.contMDiffOn.comp (contMDiffOn_of_mem_maximalAtlas hχ) fun y hy => χ.map_source hy
  refine (h2.congr fun y hy => ?_).contMDiffAt (χ.open_source.mem_nhds (mem_chart_source E x))
  change P.u (t,y,θ) = P.u (t,χ.symm (χ y),θ)
  rw [χ.left_inv hy]

end Continuity

section Level

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {t : ℝ} {θ : A}
    (ht : t ∈ J.carrier) (hθ : θ ∈ O)
include ht hθ

/-- At every time and angle the phase is a regular function on the whole slice. -/
theorem regular : Coarea.RegularLevel (D.h t) univ (fun x => P.u (t,x,θ)) where
  dimension := by rw [D.dimension]; norm_num
  metric := D.riemannian t ht
  open_set := isOpen_univ
  smooth := (slice_smooth P hθ ht).contMDiffOn
  regular p _ := dx_ne_zero P (p := (t,p)) ht hθ

/-- The coarea factor `|∇u|⁻¹` is the null lapse. -/
theorem regular_lapse (x : M) : (regular P ht hθ).lapse x = P.b (t,x) θ :=
  congrArg (·⁻¹) (P.rate_eq (p := (t,x)) ht hθ).symm

end Level

end Curvature.Optical.PhaseSlab
