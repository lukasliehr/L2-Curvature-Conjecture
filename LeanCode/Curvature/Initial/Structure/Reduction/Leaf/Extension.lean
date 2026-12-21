import Curvature.Initial.Structure.Hessian.Connection

/-!
# Smooth ambient extensions of leaf vector fields

For `st:initial-angular:reductions`, work on an open neighbourhood
of the point where both the ambient tensor and the extension are smooth.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Atlas
variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false


theorem extend_test (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ W : Set (level U u s), IsOpen W → x ∈ W →
    ∀ Y : TangentField Plane (level U u s), SmoothOn Y W →
    ∃ (O : Set M) (X : TangentField V M), IsOpen O ∧ x.val ∈ O ∧ O ⊆ U ∧
      SmoothOn X O ∧ ∀ᶠ z in 𝓝 x, D.incl s z (Y z) = X z.val := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro W ho hx Y hY
  obtain ⟨A,ha⟩ := Hypersurface.adapted_at (D.embedding s) x
  obtain ⟨B,hB⟩ := A.L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr A.injective)
  let L : V →L[ℝ] Plane := B.toContinuousLinearMap
  have hL (w : Plane) : L (A.L w) = w := DFunLike.congr_fun hB w
  let R := A.χ.target ∩ A.χ.symm ⁻¹' W
  let f := A.L ∘ vectorCoords A.χ Y ∘ L
  let X : TangentField V M := fun q => (mfderiv I I A.ψ q).inverse (f (A.ψ q))
  have hz (q : M) (hq : q ∈ A.ψ.source) : vectorCoords A.ψ X (A.ψ q) = f (A.ψ q) := by
    rw [vectorCoords_apply A.hψ hq]
    exact (show (mfderiv I I A.ψ q).IsInvertible from ⟨Atlas.differential A.hψ hq, rfl⟩).self_apply_inverse _
  let O := A.ψ.source ∩ A.ψ ⁻¹' (L ⁻¹' R)
  have hr : IsOpen R := A.χ.isOpen_inter_preimage_symm ho
  have hO : IsOpen O := A.ψ.isOpen_inter_preimage (hr.preimage L.continuous)
  have hm : x.val ∈ O := by
    refine ⟨A.maps ha,?_⟩
    change L (A.ψ x.val) ∈ R
    rw [A.coord x ha,hL]
    exact ⟨A.χ.map_source ha,show A.χ.symm (A.χ x) ∈ W by rwa [A.χ.left_inv ha]⟩
  refine ⟨O ∩ U,X,hO.inter D.open_set,⟨hm,x.property.1⟩,inter_subset_right,?_,?_⟩
  · intro p hp
    apply ContMDiffAt.contMDiffWithinAt
    apply (vectorCoords_regularAt_iff A.hψ hp.1.1 (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mp
    have hc : ContDiffAt ℝ ∞ f (A.ψ p) :=
      A.L.contDiff.contDiffAt.comp _ (((vectorCoords_regularOn A.hχ (by simp) ho hY).contDiffAt
        (hr.mem_nhds hp.1.2)).comp _ L.contDiff.contDiffAt)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [A.ψ.open_target.mem_nhds (A.ψ.map_source hp.1.1)] with y hy
    obtain ⟨q,hq,rfl⟩ := A.ψ.surjOn hy
    exact hz q hq
  · filter_upwards [A.χ.open_source.mem_nhds ha] with q hq
    apply (Atlas.differential A.hψ (A.maps hq)).injective
    rw [← vectorCoords_apply A.hψ (A.maps hq) X,hz _ (A.maps hq)]
    change Atlas.differential A.hψ (A.maps hq) (mfderiv J I (Subtype.val : level U u s → M) q (Y q)) = _
    rw [A.differential_map (D.embedding s) hq]
    simp only [f,Function.comp_apply,A.coord q hq,hL,vectorCoords_apply A.hχ hq]

end Curvature.Initial.LocalLevels.Data
