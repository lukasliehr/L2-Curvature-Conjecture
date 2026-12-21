import Curvature.Registration.ReversedPrefix.Terminal
import Curvature.Registration.WaveHit.Graphs
import Curvature.Registration.EndModel.Reference
import Curvature.Geometry.IsometricPullbacks.Metric

/-!
# Graphs over the common end model

For `st:fd217-1:registration`, compose the common label chart with the
inverse terminal slice of the reversed slab. This chart has the exact
label domain and values required for the comparison of normal segments.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)
open SmallGraph (acceleration openCylinder)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)
local notation "D₄" => 𝓘(ℝ,Target)

variable {D : MaximalData} {x : D.M} {a b A B : ℝ} {G : Target → Chart.Form Target}
    {χ : OpenPartialHomeomorph D.M X}

private theorem terminal_form {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    (H : EndModel.Match D x a B G χ) (e : D.M ≃ₘ^∞⟮S,S⟯ N)
    {k : BilinearField S N} {l : BilinearField S D.M}
    {L : BilinearField D₄ (openCylinder a)}
    (he : inducedField S S e k = l)
    (hl : ∀ q ∈ χ.source, inducedField S D₄ (H.toCylinder.reference.zeroLevel ∘ χ) L q = l q) :
    ∀ q ∈ (IsometricPullback.chart e.symm χ).source,
      inducedField S D₄ (H.toCylinder.reference.zeroLevel ∘ IsometricPullback.chart e.symm χ) L q =
        k q := by
  intro q hq
  let f := H.toCylinder.reference.zeroLevel ∘ χ
  have hm : MapsTo χ χ.source H.toCylinder.reference.zeroDomain := by
    intro z hz
    have hh : χ z ∈ ball (0:X) 5 := H.target ▸ χ.map_source hz
    exact H.toCylinder.zero_mem ((mem_ball_zero_iff.mp hh).trans (by norm_num))
  have hd : MDifferentiableAt S D₄ f (e.symm q) :=
    ((H.toCylinder.reference.zeroLevel_smooth.comp (contMDiffOn_of_mem_maximalAtlas H.chart)
      hm).contMDiffAt (χ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  refine Eq.trans ?_ (congrFun (IsometricPullback.symm e he) q)
  change inducedField S D₄ (f ∘ e.symm) L q = _
  ext v w
  rw [inducedField_apply,inducedField_apply,← hl (e.symm q) hq,inducedField_apply,
    mfderiv_comp _ hd (e.symm.mdifferentiable (by simp) _)]
  rfl

namespace Physical

variable {M : Type*} [TopologicalSpace M] [ChartedSpace TimeCut.Half M] [IsManifold R ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {J : Time.Domain} {g : BilinearField R M} {t : M → ℝ} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical R g J t F 0 b D.g)

/-- The exterior propagation argument (`st:fe001-1:local`) uses a
single tolerance chosen from the annular wave and the cutoff. -/
theorem small_graphs_of_match (hs : h.Smooth) (hz : h.Vacuum)
    (hg : h.param.metric 0 = D.g) (hk : h.param.second h.space 0 = D.k)
    (hA : 0 ≤ A) (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) (ht : b ≤ SmallGraph.delta a ε A B)
    (hn : ∀ p, lapse R g t p ≤ 1) (ha : ∀ p, Real.sqrt (g p (acceleration h p) (acceleration h p)) ≤ A)
    (H : EndModel.Match D x a B G χ) :
    letI := h.reflection.charts (t := t)
    letI := h.reflection.manifold (t := t)
    ∃ (c : J) (e : OpenPartialHomeomorph (Leaf J (h.reflection.clock t) c) X),
      c.val = b ∧ SmallGraph.Conclusion h.reverse (SmallGraph.cylinder a 6) G e ε ∧
      χ.source = (h.reverse.slice c) ⁻¹' e.source ∧ ∀ x ∈ χ.source, e (h.reverse.slice c x) = χ x := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  let c : J := ⟨b,h.interval.ge (right_mem_Icc.mpr h.lt.le)⟩
  let E := h.reverse.slice c
  let e := IsometricPullback.chart E.symm χ
  let C := H.toCylinder
  refine ⟨c,e,rfl,?_,?_,?_⟩
  · have hl (p : M) : lapse R g (h.reflection.clock t) p ≤ 1 :=
      (h.reverse_lapse p).trans_le (hn p)
    have hu (p : M) : Real.sqrt (g p (acceleration h.reverse p) (acceleration h.reverse p)) ≤ A := by
      rw [h.reverse_acceleration]
      exact ha p
    obtain ⟨h₁,h₂⟩ := h.reverse_terminal c rfl
    have hat := IsometricPullback.chart_atlas E.symm H.chart
    exact SmallGraph.small_graphs C.height hε hA hB
      (h.reverse_smooth hs) (h.reverse_vacuum hz) (c := c) rfl ht hl hu
      C.lorentz C.orient C.future (fun q => C.space q q.property) C.vacuumField
      C.model.norm C.inverse C.derivative C.model.close C.model.row C.lower hat H.target
      (terminal_form H E (h₁.trans hg) H.first)
      (terminal_form H E (h₂.trans (congrArg Neg.neg hk)) H.second)
  · change χ.source = E ⁻¹' (E.symm ⁻¹' χ.source)
    ext z
    simp
  · intro z _
    exact congrArg χ (E.symm_apply_apply z)

theorem graphs_of_match (hs : h.Smooth) (hz : h.Vacuum)
    (hg : h.param.metric 0 = D.g) (hk : h.param.second h.space 0 = D.k)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (ht : b ≤ SmallGraph.delta a (1/100) A B)
    (hn : ∀ p, lapse R g t p ≤ 1) (ha : ∀ p, Real.sqrt (g p (acceleration h p) (acceleration h p)) ≤ A)
    (H : EndModel.Match D x a B G χ) : WaveHit.graphs h G a χ :=
  h.small_graphs_of_match hs hz hg hk hA hB (by norm_num : (0:ℝ) < 1/100) ht hn ha H

end Physical
end Curvature.Registration
