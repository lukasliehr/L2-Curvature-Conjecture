import Curvature.WaveAtlas.Assignments

/-!
# Restricting and translating the original product charts

Lemma `st:fd203-3:images`. The intersection with the full label
patch is redundant on the assigned extended domain. Consequently
all inverse and source identities use the prescribed initial
domain, even on a translate of the restricted end.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Assignments

open Harmonic (X)
open Einstein (point spacePart)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R H Λ M T J a t : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (D : Assignments L E) (Q : PatchFamily P C T J) (ha : 0 < a) (hT : 2*a < T)
    (hc : Flow.c Λ*T ≤ r/32) (α : A) (k : D.Label)

theorem point_add (s t : ℝ) (x y : X) :
    point s x + point t y = point (s+t) (x+y) :=
  (map_add Einstein.spacetime (s,x) (t,y)).symm

theorem point_sub (s t : ℝ) (x y : X) :
    point s x - point t y = point (s-t) (x-y) :=
  (map_sub Einstein.spacetime (s,x) (t,y)).symm

def chart (a : ℝ) (ha : 0 < a) (α : A) (k : D.Label) :
    OpenPartialHomeomorph (OpenSlab a Y) Einstein.X :=
  ((Q.chart a ha α (D.patch k)).restrOpen {p | p.2 ∈ D.domain k}
    ((D.domain_open k).preimage continuous_snd)).transHomeomorph
      (Homeomorph.subRight (point 0 (D.center k)))

include hT in
theorem chart_source :
    (D.chart Q a ha α k).source = {p | p.2 ∈ D.domain k} := by
  change (Q.chart a ha α (D.patch k)).source ∩ {p | p.2 ∈ D.domain k} = _
  rw [Q.chart_source ha hT]
  exact inter_eq_right.mpr fun _ hp => D.domain_sub k hp

theorem chart_sub (p : OpenSlab a Y) :
    D.chart Q a ha α k p = Q.chart a ha α (D.patch k) p - point 0 (D.center k) := rfl

theorem chart_time (p : OpenSlab a Y) : D.chart Q a ha α k p 0 = p.1.val := by
  rw [D.chart_sub,PiLp.sub_apply,Einstein.point_time,sub_zero,Q.chart_time]

theorem chart_apply (p : OpenSlab a Y) (hp : p.2 ∈ D.domain k) :
    D.chart Q a ha α k p = point p.1.val (D.Ymap Q α k (p.1.val,D.ψ k p.2)) := by
  rw [D.chart_sub]
  change point p.1.val ((Q.patch α (D.patch k)).Y (p.1.val,L.θ (D.patch k) p.2)) -
    point 0 (D.center k) = _
  rw [point_sub,sub_zero,Ymap]
  exact congrArg (fun y => point p.1.val
    ((Q.patch α (D.patch k)).Y (p.1.val,y) - D.center k)) (D.shift k hp.1).2.symm

theorem chart_smooth :
    ContMDiffOn A₄ D₄ ∞ (D.chart Q a ha α k) (D.chart Q a ha α k).source :=
  ((Q.chart_smooth ha α (D.patch k)).mono inter_subset_left).sub_const _

theorem chart_inverse_smooth :
    ContMDiffOn D₄ A₄ ∞ (D.chart Q a ha α k).symm (D.chart Q a ha α k).target := by
  have hh : ContMDiff D₄ D₄ ∞ (fun z => z + point 0 (D.center k)) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
  exact (Q.chart_inverse_smooth ha α (D.patch k)).comp hh.contMDiffOn (fun _ hx => hx.1)

include hT in
theorem chart_same {i j : Index r H N₁} (he : (E.chart i).EqOnSource (E.chart j)) :
    (D.chart Q a ha α (some i)).EqOnSource (D.chart Q a ha α (some j)) := by
  have hs := D.chart_source Q ha hT α (some i)
  refine ⟨by rw [hs,D.chart_source Q ha hT,D.domain_eq he],fun p hp => ?_⟩
  have hi : p.2 ∈ D.domain (some i) := hs.le hp
  have hj : p.2 ∈ D.domain (some j) := (D.domain_eq he).le hi
  rw [D.chart_apply Q ha α _ p hi,D.chart_apply Q ha α _ p hj,(D.same_maps Q α he).1,
    ψ,ψ,he.eqOn hi.1]

include hT in
theorem target_iff (z : Einstein.X) :
    z ∈ (D.chart Q a ha α k).target ↔
      z 0 ∈ Ioo (-(2*a)) (2*a) ∧
        ∃ x ∈ D.extent k, D.Ymap Q α k (z 0,x) = spacePart z := by
  constructor
  · intro hz
    obtain ⟨p,hp,rfl⟩ := (D.chart Q a ha α k).surjOn hz
    have hh : p.2 ∈ D.domain k := (D.chart_source Q ha hT α k).le hp
    rw [D.chart_time,D.chart_apply Q ha α _ p hh,Einstein.spacePart_point]
    exact ⟨p.1.property,_,hh.2,rfl⟩
  · rintro ⟨ht,x,hx,he⟩
    let p : OpenSlab a Y := (⟨z 0,ht⟩,(D.ψ k).symm x)
    have hu := D.target k hx
    have hh : p.2 ∈ D.domain k :=
      ⟨(D.ψ k).map_target hu,by change D.ψ k ((D.ψ k).symm x) ∈ D.extent k; rwa [(D.ψ k).right_inv hu]⟩
    have hp : p ∈ (D.chart Q a ha α k).source := (D.chart_source Q ha hT α k).symm.le hh
    have hv := (D.chart Q a ha α k).map_source hp
    rwa [D.chart_apply Q ha α k p hh,show D.ψ k p.2 = x from (D.ψ k).right_inv hu,
      show p.1.val = z 0 from rfl,he,Einstein.point_spacePart] at hv

end Curvature.WaveAtlas.Assignments
