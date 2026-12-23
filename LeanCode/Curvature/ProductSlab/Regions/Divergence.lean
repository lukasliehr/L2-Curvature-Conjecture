import Curvature.Geometry.NormalWave.Weight
import Curvature.Optical.PhaseSlab.Coefficients
import Curvature.Optical.AngularGeometry.SlabOrientation

/-!
# The divergence of a current on a normal slab

For `st:improve1:fixed:regions`. The divergence `D_αJ^α` is the trace of the covariant derivative.
In every product chart it is `ρ⁻¹ ∂_a(ρJ^a)` with `ρ = √|det 𝐠|`, it is smooth up to the included
times, and it obeys the product rule. A slab can be restricted to a smaller time domain, which does
not change the connection at interior times.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Chart (Form Lin traceL traceL_eq_sum traceL_eq_of_intertwines basisDensity christoffel)
open ClosedData (coords)
open NormalFoliation.OrientedVolume (timeFirst)
open PhaseSlab (smooth_covIn smooth_metricIn)
open Slab (side coord)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

/-- The restriction of a normal slab to a smaller time domain. -/
def subslab (D : NormalSlab J E M) {I : Time.Domain} (h : I.carrier ⊆ J.carrier) :
    NormalSlab I E M where
  dimension := D.dimension
  n := D.n
  h := D.h
  positive t ht := D.positive t (h ht)
  riemannian t ht := D.riemannian t (h ht)
  smooth_n χ hχ t ht x hx := by
    obtain ⟨U,g,ho,hz,hg,he⟩ := D.smooth_n χ hχ t (h ht) x hx
    exact ⟨U,g,ho,hz,hg,he.filter_mono (nhdsWithin_mono _ (prod_mono_left h))⟩
  smooth_h χ hχ t ht x hx := by
    obtain ⟨U,g,ho,hz,hg,he⟩ := D.smooth_h χ hχ t (h ht) x hx
    exact ⟨U,g,ho,hz,hg,he.filter_mono (nhdsWithin_mono _ (prod_mono_left h))⟩

/-- The divergence `D_αY^α` of a spacetime vector field. -/
def currentDivergence (D : NormalSlab J E M) (Y : ℝ × M → ℝ × E) (p : ℝ × M) : ℝ :=
  traceL (D.cov p Y)

variable (D : NormalSlab J E M) {Y Y' : ℝ × M → ℝ × E} {f : ℝ × M → ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem side_nhds {z : ℝ × E} (hz : z.1 ∈ interior J.carrier) : side J.carrier E ∈ 𝓝 z :=
  prod_mem_nhds (mem_interior_iff_mem_nhds.mp hz) univ_mem

/-- The connection of a restricted slab is unchanged at the interior times. -/
theorem subslab_cov {I : Time.Domain} (h : I.carrier ⊆ J.carrier) (hp : p.1 ∈ interior I.carrier) :
    (D.subslab h).cov p Y = D.cov p Y := by
  have h₁ : (coords (chartAt E p.2) p).1 ∈ interior I.carrier := hp
  have h₂ : (coords (chartAt E p.2) p).1 ∈ interior J.carrier := interior_mono h hp
  simp only [cov,covIn,ΓIn]
  rw [fderivWithin_of_mem_nhds (side_nhds h₁),fderivWithin_of_mem_nhds (side_nhds h₂),
    fderivWithin_of_mem_nhds (side_nhds h₁),fderivWithin_of_mem_nhds (side_nhds h₂)]
  rfl

theorem subslab_divergence {I : Time.Domain} (h : I.carrier ⊆ J.carrier)
    (hp : p.1 ∈ interior I.carrier) :
    (D.subslab h).currentDivergence Y p = D.currentDivergence Y p :=
  congrArg traceL (D.subslab_cov h hp)

omit [FiniteDimensional ℝ E] in
theorem rep_smul (χ : OpenPartialHomeomorph M E) (f : ℝ × M → ℝ) (Y : ℝ × M → ℝ × E) :
    rep χ (fun p => f p • Y p) = fun z => coord χ f z • rep χ Y z :=
  funext fun z => map_smul (frame χ (z.1,χ.symm z.2)) _ _

omit [FiniteDimensional ℝ E] in
theorem SmoothVector.smul (hf : SmoothFunction J E f) (hY : SmoothVector J Y) :
    SmoothVector J fun p => f p • Y p := fun χ hχ => by
  rw [rep_smul]
  exact (hf χ hχ).smul (hY χ hχ)

omit [FiniteDimensional ℝ E] in
/-- The time component of a smooth field. -/
theorem SmoothVector.time (hY : SmoothVector J Y) : SmoothFunction J E fun p => (Y p).1 :=
  fun χ hχ => ((hY χ hχ).fst : ContDiffOn ℝ ∞ (fun z => (rep χ Y z).1) (region J χ))

omit [FiniteDimensional ℝ E] in
theorem SmoothFunction.mono {I : Time.Domain} (h : I.carrier ⊆ J.carrier)
    (hf : SmoothFunction J E f) : SmoothFunction I E f := fun χ hχ =>
  (hf χ hχ).mono fun _ hz => ⟨⟨h hz.1.1,hz.1.2⟩,hz.2⟩

omit [FiniteDimensional ℝ E] in
theorem SmoothVector.mono {I : Time.Domain} (h : I.carrier ⊆ J.carrier)
    (hY : SmoothVector J Y) : SmoothVector I Y := fun χ hχ =>
  (hY χ hχ).mono fun _ hz => ⟨⟨h hz.1.1,hz.1.2⟩,hz.2⟩

section Chart

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The differential of a smooth function does not depend on the time domain. -/
theorem diff_mono {I : Time.Domain} (h : I.carrier ⊆ J.carrier) (hf : SmoothFunction J E f)
    (hp : p.1 ∈ I.carrier) : (diff I f p : Lin (ℝ × E) ℝ) = diff J f p :=
  fderivWithin_subset (prod_mono_left h) (side_unique I E _ ⟨hp,mem_univ _⟩)
    (PhaseSlab.differentiable_preferred hf (h hp))

/-- The divergence in a product chart. -/
theorem divergence_chart (hY : SmoothVector J Y) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) :
    D.currentDivergence Y p = traceL (D.covIn χ (rep χ Y) (coords χ p)) :=
  traceL_eq_of_intertwines (frame_injective hχ hx) (D.cov_chart hY hχ hp hx)

/-- The divergence of a smooth field is smooth up to the included times. -/
theorem smooth_divergence (hY : SmoothVector J Y) :
    SmoothFunction J E (D.currentDivergence Y) := fun χ hχ => by
  let b := finBasis ℝ (ℝ × E)
  have h : ContDiffOn ℝ ∞ (fun z => ∑ i, (b.coord i).toContinuousLinearMap
      (D.covIn χ (rep χ Y) z (b i))) (region J χ) := ContDiffOn.sum fun i _ =>
    (ContinuousLinearMap.contDiff _).comp_contDiffOn
      (smooth_covIn (D := D) hχ (hY χ hχ) contDiffOn_const)
  refine h.congr fun z hz => ?_
  have h₁ := D.divergence_chart hY hχ (p := (z.1,χ.symm z.2)) hz.1.1 (χ.map_target hz.2.2)
  rw [show coords χ (z.1,χ.symm z.2) = z from Prod.ext rfl (χ.right_inv hz.2.2),
    traceL_eq_sum _ b] at h₁
  exact h₁

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The divergence only depends on the field within the slab. -/
theorem divergence_congr (h : ∀ q : ℝ × M, q.1 ∈ J.carrier → Y q = Y' q) (hp : p.1 ∈ J.carrier) :
    D.currentDivergence Y p = D.currentDivergence Y' p := by
  have h₁ : EqOn (rep (chartAt E p.2) Y) (rep (chartAt E p.2) Y')
      (region J (chartAt E p.2)) := fun z hz => by rw [rep,rep,h _ hz.1.1]
  exact congrArg traceL (D.covIn_congr h₁ (point_region hp))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The divergence vanishes where the field is zero nearby within the slab. -/
theorem divergence_zero {O : Set (ℝ × M)} (hO : IsOpen O) (hq : p ∈ O)
    (h : ∀ q ∈ O, q.1 ∈ J.carrier → Y q = 0) (hp : p.1 ∈ J.carrier) :
    D.currentDivergence Y p = 0 := by
  let χ := chartAt E p.2
  let z := coords χ p
  have hx : χ p.2 ∈ χ.target := χ.map_source (mem_chart_source E p.2)
  have hc : ContinuousAt (fun w : ℝ × E => (w.1,χ.symm w.2)) z := continuousAt_fst.prodMk
    ((χ.continuousAt_symm hx).comp (f := Prod.snd) (x := z) continuousAt_snd)
  have hz : (z.1,χ.symm z.2) = p := Prod.ext rfl (χ.left_inv (mem_chart_source E p.2))
  have h₁ : ∀ᶠ w in 𝓝 z, (w.1,χ.symm w.2) ∈ O :=
    hc.eventually (hO.mem_nhds (show (z.1,χ.symm z.2) ∈ O from hz ▸ hq))
  have h₂ : rep χ Y =ᶠ[𝓝[side J.carrier E] z] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h₁] with w hw hw'
    rw [rep,h _ hw' hw.1,map_zero]
  have h₃ : rep χ Y z = 0 := h₂.self_of_nhdsWithin ⟨hp,mem_univ _⟩
  have h₄ : D.cov p Y = 0 := by
    change fderivWithin ℝ (rep χ Y) (side J.carrier E) z + (D.ΓIn χ z).flip (rep χ Y z) = 0
    rw [h₂.fderivWithin_eq h₃,h₃,map_zero,fderivWithin_const_apply,add_zero]
  rw [currentDivergence,h₄,map_zero]

omit [FiniteDimensional ℝ E] in
private theorem vector_differentiable (hY : SmoothVector J Y) (hp : p.1 ∈ J.carrier) :
    DifferentiableWithinAt ℝ (rep (chartAt E p.2) Y) (side J.carrier E)
      (coords (chartAt E p.2) p) :=
  ((hY _ (preferred_atlas p) _ (point_region hp)).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ ((isOpen_univ.prod (chartAt E p.2).open_target).mem_nhds
      (point_region (J := J) hp).2))).differentiableWithinAt (by simp)

/-- The product rule for the divergence. -/
theorem divergence_smul (hf : SmoothFunction J E f) (hY : SmoothVector J Y)
    (hp : p.1 ∈ J.carrier) : D.currentDivergence (fun q => f q • Y q) p =
      f p * D.currentDivergence Y p + diff J f p (Y p) := by
  let χ := chartAt E p.2
  let z := coords χ p
  have hx : p.2 ∈ χ.source := mem_chart_source E p.2
  have hu := side_unique J E z ⟨hp,mem_univ _⟩
  have h₁ := (PhaseSlab.differentiable_preferred hf hp).hasFDerivWithinAt
  have h₂ := (vector_differentiable hY hp).hasFDerivWithinAt
  have h₃ : D.cov p (fun q => f q • Y q) = f p • D.cov p Y + (diff J f p).smulRight (Y p) := by
    have h₄ : coord χ f z = f p := coord_apply hx f
    have h₅ : rep χ Y z = Y p := (rep_coords hx Y).trans (frame_preferred p _)
    have h₆ := (h₁.smul h₂).fderivWithin hu
    change fderivWithin ℝ (rep χ fun q => f q • Y q) (side J.carrier E) z +
      (D.ΓIn χ z).flip (rep χ (fun q => f q • Y q) z) = f p •
        (fderivWithin ℝ (rep χ Y) (side J.carrier E) z + (D.ΓIn χ z).flip (rep χ Y z)) + _
    rw [rep_smul]
    refine (congrArg₂ (· + ·) h₆ (map_smul (D.ΓIn χ z).flip _ _)).trans ?_
    change coord χ f z • _ + (diff J f p).smulRight (rep χ Y z) + coord χ f z • _ = _
    rw [h₄,h₅,smul_add]
    abel
  rw [currentDivergence,h₃,map_add,map_smul,smul_eq_mul]
  exact congrArg (_ + ·) (LinearMap.trace_smulRight (diff J f p).toLinearMap (Y p))

theorem divergence_sum {ι : Type*} (s : Finset ι) {Y : ι → ℝ × M → ℝ × E}
    (hY : ∀ i, SmoothVector J (Y i)) (hp : p.1 ∈ J.carrier) :
    D.currentDivergence (fun q => ∑ i ∈ s, Y i q) p = ∑ i ∈ s, D.currentDivergence (Y i) p := by
  let χ := chartAt E p.2
  let z := coords χ p
  have hu := side_unique J E z ⟨hp,mem_univ _⟩
  have h₁ : rep χ (fun q => ∑ i ∈ s, Y i q) = fun w => ∑ i ∈ s, rep χ (Y i) w :=
    funext fun w => map_sum (frame χ (w.1,χ.symm w.2)) _ _
  have h₂ : D.cov p (fun q => ∑ i ∈ s, Y i q) = ∑ i ∈ s, D.cov p (Y i) := by
    change fderivWithin ℝ (rep χ fun q => ∑ i ∈ s, Y i q) (side J.carrier E) z +
      (D.ΓIn χ z).flip (rep χ (fun q => ∑ i ∈ s, Y i q) z) = ∑ i ∈ s,
        (fderivWithin ℝ (rep χ (Y i)) (side J.carrier E) z + (D.ΓIn χ z).flip (rep χ (Y i) z))
    rw [h₁,fderivWithin_fun_sum hu fun i _ => vector_differentiable (hY i) hp,
      Finset.sum_add_distrib,map_sum]
  rw [currentDivergence,h₂,map_sum]
  rfl

/-- The divergence at the interior times in terms of the density `√|det 𝐠|` of a chart. -/
theorem divergence_density (b : Basis (Fin 3) ℝ E) (hY : SmoothVector J Y)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : ℝ × E} (hz : z.1 ∈ interior J.carrier)
    (hy : z.2 ∈ χ.target) : D.density b χ z * D.currentDivergence Y (z.1,χ.symm z.2) =
      traceL (fderiv ℝ (fun w => D.density b χ w • rep χ Y w) z) := by
  let U : Set (ℝ × E) := interior J.carrier ×ˢ χ.target
  have hU : IsOpen U := isOpen_interior.prod χ.open_target
  have hs : U ⊆ region J χ := fun w hw => ⟨⟨interior_subset hw.1,mem_univ _⟩,mem_univ _,hw.2⟩
  have hg : Chart.IsMetricOn (D.metricIn χ) U := {
    isOpen := hU
    smooth := (smooth_metricIn hχ).mono hs
    symm := fun w hw => D.metricIn_symm ⟨interior_subset hw.1,hw.2⟩ hχ
    invertible := fun w hw => D.metricIn_invertible ⟨interior_subset hw.1,hw.2⟩ hχ }
  have hz' : z ∈ U := ⟨hz,hy⟩
  have hd : DifferentiableAt ℝ (rep χ Y) z :=
    (((hY χ hχ).mono hs).contDiffAt (hU.mem_nhds hz')).differentiableAt (by simp)
  have h₁ := hg.divergence_basis hz' (timeFirst b) hd
  have h₂ : D.covIn χ (rep χ Y) z =
      fderiv ℝ (rep χ Y) z + christoffel (D.metricIn χ) z (rep χ Y z) := by
    rw [covIn,ΓIn,fderivWithin_of_mem_nhds (side_nhds hz),fderivWithin_of_mem_nhds (side_nhds hz)]
    exact congrArg (_ + ·) (ContinuousLinearMap.ext fun X => hg.christoffel_symm hz' X _)
  have h₃ := D.divergence_chart hY hχ (p := (z.1,χ.symm z.2)) (interior_subset hz)
    (χ.map_target hy)
  rw [show coords χ (z.1,χ.symm z.2) = z from Prod.ext rfl (χ.right_inv hy)] at h₃
  rw [h₃,h₂,mul_comm]
  exact h₁

end Chart

end Curvature.Optical.AngularGeometry.NormalSlab
