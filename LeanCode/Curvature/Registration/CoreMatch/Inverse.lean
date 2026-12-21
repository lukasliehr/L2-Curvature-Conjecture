import Curvature.Einstein.Cap

/-!
# Inverse labels and normal of a cap match

For `st:fd217-1:registration`, use the image of the whole boundary
part of the source. This gives both inverse identities everywhere
on the initial face of the target neighbourhood.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.CoreMatch

open Einstein.Cap (Half Space Face LocalMatch Compatible)

local notation "I" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)
variable {M M' N : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N]
    [ChartedSpace Half M] [ChartedSpace Half M'] [ChartedSpace Space N]
    [IsManifold I ∞ M] [IsManifold I ∞ M']
    {ε : ℝ} {A : Face N M ε} {B : Face N M' ε} {e : OpenPartialHomeomorph M M'}

theorem inverse_face (h : LocalMatch A B e) (x : N) (hx : B.j x ∈ e.target) :
    e.symm (B.j x) = A.j x ∧ mfderiv I I e.symm (B.j x) (B.T x) = A.T x := by
  have hm : B.j x ∈ e.target ∩ (I).boundary M' := ⟨hx,B.boundary x⟩
  rw [h.target] at hm
  obtain ⟨y,hy,he⟩ := hm
  obtain rfl := B.embedding.injective he
  have hy' : A.j y ∈ e.source := hy
  have hv := h.labels y hy'
  refine ⟨(congrArg e.symm hv.symm).trans (e.left_inv hy'),?_⟩
  have hi : e.symm ∘ e =ᶠ[𝓝 (A.j y)] id :=
    (e.open_source.eventually_mem hy').mono fun _ hz => e.left_inv hz
  have hd := hi.mfderiv_eq («I» := I) (I' := I)
  rw [mfderiv_comp _ (h.inverse.differentiable (e.map_source hy'))
    (h.isometry.differentiable hy'),mfderiv_id] at hd
  have hh := DFunLike.congr_fun hd (A.T y)
  change mfderiv I I e.symm (e (A.j y)) (mfderiv I I e (A.j y) (A.T y)) = A.T y at hh
  rw [h.normal y hy',hv] at hh
  exact hh

/-- Adding one label makes a representative available even when the
given compact set is empty. The full label space is nonempty. -/
theorem open_match [T2Space M] [T2Space M'] [IsManifold S ∞ N] [Nonempty N]
    (h : Compatible A B) {K : Set N} (hc : IsCompact K) :
    ∃ e : OpenPartialHomeomorph M M', LocalMatch A B e ∧ ∀ x ∈ K, A.j x ∈ e.source := by
  let x₀ := Classical.arbitrary N
  obtain ⟨m⟩ := h.matching (hc.insert x₀)
  have hp := m.left (mem_image_of_mem A.j (mem_insert x₀ K))
  obtain ⟨e,he,hs,_,_⟩ := m.representative ⟨A.j x₀,hp⟩
  exact ⟨e,he,fun x hx => hs.symm ▸ m.left (mem_image_of_mem A.j (mem_insert_of_mem _ hx))⟩

end Curvature.Registration.CoreMatch
