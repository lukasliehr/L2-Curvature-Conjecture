import Curvature.Graph.Heights.Implicit.Basic
import Curvature.WaveAtlas.Local.Basic

/-!
# Joint smoothness in the working coordinate cover

An open ball about any working coordinate is enough to evaluate the
translated branch there. Transport the resulting local statement
back along the original smooth label, retaining the time coordinate.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology Curvature.WaveAtlas.Local
noncomputable section

namespace Curvature.Graph.Heights.Implicit
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "P" => 𝓘(ℝ,ℝ × X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] {s : ℝ} {y : Y} {v : ℝ → Y → ℝ}
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {c : OpenPartialHomeomorph Y X}

theorem chart (hc : c ∈ maximalAtlas I ∞ Y) (hy : y ∈ c.source)
    (h : ContDiffAt ℝ ∞ (fun z : ℝ × X => z.1 + v z.1 (c.symm z.2)) (s,c y)) :
    ContMDiffAt P R ∞ (fun z : ℝ × Y => z.1 + v z.1 z.2) (s,y) := by
  let q := fun z : ℝ × Y => (z.1,c z.2)
  have hq : ContMDiffAt P P ∞ q (s,y) :=
    contMDiffAt_of_mem_maximalAtlas (WaveAtlas.Local.labels_mem hc)
      (show (s,y) ∈ (WaveAtlas.Local.labels c).source from ⟨mem_univ _,hy⟩)
  have hu : ∀ᶠ z : ℝ × Y in 𝓝 (s,y), z.2 ∈ c.source :=
    continuousAt_snd.preimage_mem_nhds (c.open_source.mem_nhds hy)
  refine (h.contMDiffAt.comp (s,y) hq).congr_of_eventuallyEq ?_
  filter_upwards [hu] with z hz
  simp only [Function.comp_apply,q,c.left_inv hz]

theorem of_labels {J : Set ℝ}
    (h : ∀ s ∈ J, ∀ i : Index S, ∀ B : Ball S i,
      ContDiffAt ℝ ∞ (fun z : ℝ × X => z.1 + v z.1 ((label S i).symm z.2)) (s,B.x₀)) :
    ContMDiffOn P R ∞ (fun z : ℝ × Y => z.1 + v z.1 z.2) (J ×ˢ univ) := by
  rintro ⟨s,y⟩ ⟨hs,_⟩
  obtain ⟨i,hi,hy⟩ := mem_iUnion.mp ((Labels.cover S).symm.subset (mem_univ y))
  obtain ⟨B,hB⟩ := Ball.exists_center (S := S) (i := i) (x := label S i y) hy
  exact (chart (Labels.label_atlas S i) hi (s := s) (v := v) (hB ▸ h s hs i B)).contMDiffWithinAt

section Cover
open Rectangle (pair Dy Domain)
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : Domain U → V} {f : ℝ → U} {O : Set (Domain U)} {J : Set ℝ}

/-- Assemble all coordinate balls before specializing the two Banach spaces. -/
theorem covered (rep : U → Y → ℝ)
    (T : ∀ i : Index S, Ball S i → X → U → U)
    (L : ∀ i : Index S, Ball S i → U →L[ℝ] ℝ)
    (hO : IsOpen O) (hJ : IsOpen J) (hF : ContDiffOn ℝ ∞ F O) (hf : ContinuousOn f J)
    (hin : ∀ t ∈ J, pair t (f t) ∈ O) (hz : ∀ t ∈ J, F (pair t (f t)) = 0)
    (hi : ∀ t ∈ J, (Dy F t (f t)).IsInvertible)
    (hloc : ∀ s ∈ J, ∀ i : Index S, ∀ B : Ball S i,
      ∃ G : (ℝ × X) × U → V, ContDiffAt ℝ ∞ G ((s,0),f s) ∧
        (∀ᶠ u in 𝓝 (f s), G ((s,0),u) = F (pair s u)) ∧
        ∀ᶠ z : ℝ × X in 𝓝 (s,0), G (z,T i B z.2 (f z.1)) = 0)
    (ht : ∀ i B, ∀ u, T i B 0 u = u)
    (hw : ∀ i B, ∀ s, ContinuousAt f s →
      ContinuousAt (fun z : ℝ × X => T i B z.2 (f z.1)) (s,0))
    (he : ∀ i B, ∀ s : ℝ, ∀ᶠ z : ℝ × X in 𝓝 (s,0), L i B (T i B z.2 (f z.1)) =
      rep (f z.1) ((label S i).symm (B.x₀+z.2))) :
    ContDiffOn ℝ ∞ f J ∧ ContMDiffOn P R ∞ (fun z : ℝ × Y => z.1 + rep (f z.1) z.2)
      (J ×ˢ univ) := by
  refine ⟨branch hO hJ hF hf hin hz hi,of_labels S (v := fun t => rep (f t)) ?_⟩
  intro t ht' i B
  obtain ⟨G,hG,hg,hr⟩ := hloc t ht' i B
  exact translated (F := F) (G := G) (s := t) (v := f)
    (a := B.x₀) (value := fun z => rep (f z.1) ((label S i).symm z.2))
    (T i B) (L i B) (hF.contDiffAt (hO.mem_nhds (hin t ht'))) (hi t ht') (hz t ht')
    hG hg hr (hw i B t (hf.continuousAt (hJ.mem_nhds ht'))) (ht i B _) (he i B t)

end Cover
end Curvature.Graph.Heights.Implicit
