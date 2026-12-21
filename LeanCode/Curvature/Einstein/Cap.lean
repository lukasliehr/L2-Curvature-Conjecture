import Curvature.Einstein.Cap.Collar
import Curvature.Einstein.Cap.Gluing
import Curvature.Einstein.Cap.Local
import Curvature.Einstein.Cap.Neighborhood
import Curvature.Einstein.Cap.Relabel

/-!
# Same-side geometric matching at a compact cap

Proposition 27.26. The carriers N and Q are the two open spacelike
boundary patches. The prescribed diffeomorphism supplies the common
labels, including for the second product collar. Empty compact sets
are allowed without any nonemptiness restriction on the ambient spaces.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)
variable {N Q M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace Q] [ChartedSpace Space Q]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}

variable [IsManifold S ∞ N] [T2Space M] [T2Space P]
    {A : Face N M ε} {B : Face N P ε} {K : Set N}

theorem Compatible.matching (h : Compatible A B) (hc : IsCompact K) : Nonempty (Match A B K) := by
  rcases K.eq_empty_or_nonempty with rfl|hn
  · exact ⟨Match.empty A B⟩
  obtain ⟨e,hs,he⟩ := glue h.local_match hc hn
  exact ⟨he.toMatch hs⟩

def ProductMatch (A : Face N M ε) (B : Face N P ε) (K : Set N)
    (b : ℝ) (F : ℝ × N → M) : Prop :=
  ∃ (b' : ℝ) (V : Set N) (G : ℝ × N → P) (d : Match A B K),
    0 < b' ∧ b' ≤ b ∧ IsOpen V ∧ K ⊆ V ∧ Collar A b' V F ∧ Collar B b' V G ∧
    (d.source : Set M) = F '' box ε b' V ∧ (d.target : Set P) = G '' box ε b' V ∧
    (d.source : Set M) ∩ (R).boundary M = A.j '' V ∧
    (d.target : Set P) ∩ (R).boundary P = B.j '' V ∧
    ∀ z ∈ box ε b' V, ∀ hz : F z ∈ d.source, (d.map ⟨F z,hz⟩).val = G z

theorem Compatible.product (h : Compatible A B) (hc : IsCompact K)
    {b : ℝ} {F : ℝ × N → M} (hF : Collar A b univ F) : ProductMatch A B K b F := by
  rcases K.eq_empty_or_nonempty with rfl|hn
  · obtain ⟨G,hb,h₁,h₂,he,hg⟩ := empty_collars hF B
    refine ⟨b,∅,G,Match.empty A B,hb,le_rfl,isOpen_empty,Subset.rfl,h₁,h₂,
      he.symm,hg.symm,?_,?_,?_⟩
    · change ∅ ∩ _ = A.j '' ∅
      simp
    · change ∅ ∩ _ = B.j '' ∅
      simp
    · exact fun z hz => False.elim hz.2
  obtain ⟨e,hs,he⟩ := glue h.local_match hc hn
  obtain ⟨b',V,d,hb,hle,ho,hv,hd,h₁,h₂,hu,hw,hk,_,hu',hw',_,_⟩ := he.collar hF hc hs
  exact ⟨b',V,d ∘ F,hd.toMatch hk,hb,hle,ho,hv,h₁,h₂,hu,hw,hu',hw',fun _ _ _ => rfl⟩

variable [IsManifold S ∞ Q] {C : Face Q P ε}

/-- The target label map is exactly C.j ∘ ψ and its normal is C.T ∘ ψ. -/
theorem same_side (ψ : N ≃ₘ^∞⟮S,S⟯ Q) (hh : A.h = inducedField S S ψ C.h)
    (hk : A.k = inducedField S S ψ C.k) (hc : IsCompact K) :
    Nonempty (Match A (C.relabel ψ) K) ∧
      ∀ b F, Collar A b univ F → ProductMatch A (C.relabel ψ) K b F := by
  have h := compatible_relabel ψ hh hk
  exact ⟨h.matching hc,fun _ _ => h.product hc⟩

theorem same_side_product {L : Type*} [TopologicalSpace L] [ChartedSpace Space L]
    [IsManifold S ∞ L] {J : Time.Domain} {t : M → ℝ} {Y : ℝ × L → M} {c : J}
    (ψ : N ≃ₘ^∞⟮S,S⟯ Q) (hh : A.h = inducedField S S ψ C.h)
    (hk : A.k = inducedField S S ψ C.k) (hc : IsCompact K)
    (p : ClockProduct J t Y) (ht : ∀ q, t (A.j q) = c.val) (hi : Inward J c ε) :
    ∃ b, Collar A b univ (p.collarMap A c) ∧
      ProductMatch A (C.relabel ψ) K b (p.collarMap A c) := by
  obtain ⟨b,hb⟩ := p.collar ht hi
  exact ⟨b,hb,(same_side ψ hh hk hc).2 _ _ hb⟩

end Curvature.Einstein.Cap
