import Curvature.Introduction.Propagation.Local.Cover
import Curvature.Introduction.Propagation.Local.Model
import Curvature.Registration.ReversedPrefix

/-!
# An original-leaf chart from the reversed comparison

Lemma 1.27 (`st:fe001-1:local`), Steps 2–3. Reverse an actual
closed prefix, apply the small graph theorem at the chosen tolerance
and pull back its leaf chart through the reflection diffeomorphism.
The ambient point is unchanged, and the normal acquires a minus sign.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Propagation
open Harmonic (X)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)
local notation "L" => 𝓡∂ 4
local notation "E₄" => 𝓡 4
open Registration
open Registration.Scalar (Target)
open Temporal (inclusion)
open Einstein (point spacePart)
open Sobolev (axis)

local notation "D₄" => 𝓘(ℝ,Target)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace TimeCut.Half M] [IsManifold L ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField L M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D L J g t ι F) {b a A B ε : ℝ}

include d in
theorem physical (hJ : J.carrier = Icc 0 b) : Physical L g J.toDomain t F 0 b D.g :=
  ⟨hJ,d.space,d.cauchy,d.product,D.metric,D.complete⟩

theorem graph_patch (hd : d.Smooth) (hJ : J.carrier = Icc 0 b) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hε : 0 < ε) (ht : b ≤ SmallGraph.delta a ε A B)
    (hn : ∀ p : M, lapse L g t p ≤ 1)
    (ha : ∀ p : M, √(g p (d.normalAcceleration p) (d.normalAcceleration p)) ≤ A)
    {G : Target → Chart.Form Target} {χ : OpenPartialHomeomorph D.M X} {x : D.M}
    (H : EndModel.Match D x a B G χ) (s : J) :
    ∃ (Y : M → Target) (U : Set M) (e : OpenPartialHomeomorph (Leaf J.toDomain t s) X)
        (k : X → ℝ),
      IsOpen U ∧ ContMDiff L D₄ ∞ Y ∧ HasChartExtensions L D₄ Y ∧
      MapsTo Y U (SmallGraph.cylinder a 6) ∧
      (∀ p ∈ U, ∀ v w, g p v w = G (Y p) (mvfderiv L Y p v) (mvfderiv L Y p w)) ∧
      e ∈ maximalAtlas S ∞ (Leaf J.toDomain t s) ∧ e.target = ball 0 3 ∧
      MapsTo (inclusion J.toDomain t s) e.source U ∧
      Height ε k ∧ (∀ y ∈ ball (0:X) 3, Y (e.symm y).val = point (k y) y ∧
        ‖mvfderiv L Y (e.symm y).val (normal L g t (e.symm y).val)‖ ≤ 2) ∧
      d.slice s '' (χ.source ∩ χ ⁻¹' ball 0 1) ⊆ e.symm '' ball 0 2 := by
  let h := physical d hJ
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  have hc : h.Smooth := h.smooth_of_clock hd
  obtain ⟨c,φ,_,hgraph,hχ,hφ⟩ := h.small_graphs_of_match hc d.vacuum
    d.initial_metric d.initial_second hA hB hε ht hn ha H
  obtain ⟨Y,U,ho,hy,hx,_,hi,hm,hl,_,_,hp⟩ := hgraph
  obtain ⟨u,rfl⟩ := h.reflection.index.symm.surjective s
  obtain ⟨e,k,he,hes,het,hey,hk,hw⟩ := hl u
  let Z := h.reflection.relabel (t := t) u
  let E := IsometricPullback.chart Z.symm e
  have heq (y : X) : (E.symm y).val = (e.symm y).val :=
    h.reflection.relabel_apply u _
  have hev (y : Leaf J.toDomain t (h.reflection.index.symm u)) : (Z.symm y).val = y.val :=
    (h.reflection.relabel_apply u (Z.symm y)).symm.trans (congrArg Subtype.val (Z.apply_symm_apply y))
  have hs (y) : y ∈ E.source ↔ y.val ∈ U := by
    change Z.symm y ∈ e.source ↔ _
    rw [hes,mem_preimage]
    exact iff_of_eq (congrArg (· ∈ U) (hev y))
  have hz (y) : E y = spatial Y y.val :=
    (hey (Z.symm y)).trans (congrArg (spatial Y) (hev y))
  refine ⟨Y,U,E,k,ho,hy,hx,hi,fun p h => (hm p h).2,
    IsometricPullback.chart_atlas Z.symm he,het,fun y h => (hs y).mp h,
    ⟨hk,fun y h => (hw y h).2.1,fun y h => (hw y h).2.2.1⟩,?_,?_⟩
  · intro y hy'
    rw [heq]
    refine ⟨(hw y hy').1,?_⟩
    have hu := (hw y hy').2.2.2
    have hl := norm_le_norm_sub_add (pushedNormal L g (h.reflection.clock t) Y (e.symm y).val)
      (axis 0)
    have h₀ : ‖axis (d := 4) 0‖ = 1 := by simp [axis]
    have h₁ := hl.trans (add_le_add hu h₀.le)
    rw [pushedNormal,h.reverse_normal,map_neg,norm_neg] at h₁
    exact h₁.trans (by norm_num)
  · rintro _ ⟨p,hp',rfl⟩
    have hq : h.reverse.slice c p ∈ φ.source := hχ.le hp'.1
    have hr := hp (h.reverse.slice c p) hq ((hφ p hp'.1).symm ▸ hp'.2) u.val
      (h.interval.le u.property)
    have hr' : h.reverse.param.label (h.reverse.slice c p).val = p :=
      h.reverse.param.label_map c p
    dsimp only at hr
    rw [hr'] at hr
    let y := d.slice (h.reflection.index.symm u) p
    exact ⟨E y,mem_ball_zero_iff.mpr ((congrArg norm (hz y)).trans_lt hr.2),E.left_inv ((hs y).mpr hr.1)⟩

end Curvature.Propagation
