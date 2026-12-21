import Curvature.Einstein.Cap.Match

/-!
# Isometries between open neighbourhoods of a cap

An ambient partial homeomorphism has total underlying functions. An
empty source and empty target must be allowed even when exactly one
ambient space is empty. We therefore use open subtypes and record the
ambient representative wherever the domain has a point.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)
variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}

structure Match (A : Face N M ε) (B : Face N P ε) (K : Set N) where
  source : Opens M
  target : Opens P
  map : source ≃ₘ^∞⟮R,R⟯ target
  left : A.j '' K ⊆ source
  right : B.j '' K ⊆ target
  face : (source : Set M) ∩ (R).boundary M ⊆ range A.j
  image : (target : Set P) ∩ (R).boundary P = B.j '' (A.j ⁻¹' (source : Set M))
  labels : ∀ q, ∀ hq : A.j q ∈ source, (map ⟨A.j q,hq⟩).val = B.j q
  representative : ∀ _ : source, ∃ e : OpenPartialHomeomorph M P,
    LocalMatch A B e ∧ e.source = source ∧ e.target = target ∧
    ∀ p : source, (map p).val = e p.val

variable {A : Face N M ε} {B : Face N P ε} {K : Set N} {e : OpenPartialHomeomorph M P}

def LocalMatch.diffeo (h : LocalMatch A B e) :
    (⟨e.source,e.open_source⟩ : Opens M) ≃ₘ^∞⟮R,R⟯ (⟨e.target,e.open_target⟩ : Opens P) where
  toEquiv := e.toHomeomorphSourceTarget.toEquiv
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff (⟨e.target,e.open_target⟩ : Opens P) _).mp ?_
    exact h.isometry.smooth.comp_contMDiff contMDiff_subtype_val (fun x => x.property)
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff (⟨e.source,e.open_source⟩ : Opens M) _).mp ?_
    exact h.inverse.smooth.comp_contMDiff contMDiff_subtype_val (fun x => x.property)

def LocalMatch.toMatch (h : LocalMatch A B e) (hk : A.j '' K ⊆ e.source) :
    Match A B K where
  source := ⟨e.source,e.open_source⟩
  target := ⟨e.target,e.open_target⟩
  map := h.diffeo
  left := hk
  right := by
    rintro _ ⟨q,hq,rfl⟩
    have hm := hk (mem_image_of_mem A.j hq)
    exact h.labels q hm ▸ e.map_source hm
  face := h.source
  image := h.target
  labels := h.labels
  representative _ := ⟨e,h,rfl,rfl,fun _ => rfl⟩

local instance emptyOpen (Z : Type*) [TopologicalSpace Z] :
    IsEmpty (⊥ : Opens Z) := ⟨fun x => x.property⟩

def Match.empty (A : Face N M ε) (B : Face N P ε) : Match A B ∅ where
  source := ⊥
  target := ⊥
  map := {
    toEquiv := Equiv.equivOfIsEmpty _ _
    contMDiff_toFun := fun x => isEmptyElim x
    contMDiff_invFun := fun x => isEmptyElim x }
  left := by simp
  right := by simp
  face := fun _ h => False.elim h.1
  image := by simp
  labels _ hq := False.elim hq
  representative p := isEmptyElim p

end Curvature.Einstein.Cap
