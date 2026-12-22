import Curvature.Exterior.PhysicalRays.Flow
import Curvature.Exterior.PhysicalRays.Transport
import Curvature.Exterior.RayBounds

/-!
# Physical rays from a buffered annulus

Lemma 70.28 (`st:fd094-2:physical-rays`). The backward flow and
its physical momentum are smooth in the terminal spatial position
and the angular parameter. Both are restrictions of one family
on the entire closed time slab, also for a singleton segment.
-/

open Filter Set
open scoped ContDiff Real Topology
noncomputable section

namespace Curvature.Exterior.PhysicalRays

open Angular (Sphere Space)
open ScaledPhase (D B M)

variable {Λ R R₀ S : ℝ} (d : ScaledPhase Λ R R₀ S) {s L ε : ℝ}

theorem evolution (hs : s ∈ d.J) (Y : Space) (w : Sphere) (v : ℝ) (hv : v ∈ Icc 0 s) :
    HasDerivWithinAt (fun t => position d s (t,Y,w))
      (d.V v (position d s (v,Y,w)) (covector d s (v,Y,w))) (Icc 0 s) v ∧
    HasDerivWithinAt (fun t => covector d s (t,Y,w))
      (d.W v (position d s (v,Y,w)) (covector d s (v,Y,w))) (Icc 0 s) v := by
  have hi : Icc 0 s ⊆ d.J := Icc_subset_Icc_right hs.2
  have hd := ((flow d hs Y w).2 v (hi hv)).mono hi
  exact ⟨hd,along d hi hv w hd⟩

theorem physical_rays (hs : s ∈ d.J) (hR : R₀ < R/2) (hΛ : √Λ/R < 1/16)
    (hL : 1 ≤ L) (hε : 0 ≤ ε) (hsmall : L*ε ≤ 1/4)
    (hW : ∀ v ∈ d.J, ∀ Z ∈ D, ∀ Q ∈ M, ‖d.W v Z Q‖ ≤ L*ε) :
    ∃ X P : Family, Rays d s L ε X P := by
  have hi : Icc 0 s ⊆ d.J := Icc_subset_Icc_right hs.2
  have hb (Y : Space) (hY : Y ∈ B) (w : Sphere) :=
    bounds (X := fun v => position d s (v,Y,w)) (P := fun v => covector d s (v,Y,w))
      hs hR hΛ hL hε hsmall hW hY w
      (fun _ hv => (evolution d hs Y w _ hv).1.continuousWithinAt)
      (fun _ hv => (evolution d hs Y w _ hv).2.continuousWithinAt)
      (flow d hs Y w).1 (fun _ hv => d.p_ne_zero (hi hv) _ w)
      (fun h => d.p_affine h w) (fun v hv => by
        have hn := Icc_mem_nhds hv.1 hv.2
        have he := evolution d hs Y w v (Ioo_subset_Icc_self hv)
        exact ⟨he.1.hasDerivAt hn,he.2.hasDerivAt hn⟩)
  have hsub : Icc 0 s ×ˢ B ×ˢ (univ : Set Sphere) ⊆ d.J ×ˢ univ :=
    prod_mono hi (subset_univ _)
  exact ⟨position d s,covector d s,(smooth_position d hs).mono hsub,
    (smooth_covector d hs).mono hsub,fun Y _ w => (flow d hs Y w).1,
    fun Y hY w => (hb Y hY w).1,fun Y hY w => (hb Y hY w).2.1,
    fun _ _ _ _ _ => rfl,fun v hv Y hY w => ((hb Y hY w).2.2 v hv).1,
    fun v hv Y hY w => ((hb Y hY w).2.2 v hv).2.1,
    fun v hv Y hY w => ((hb Y hY w).2.2 v hv).2.2,
    fun v hv Y _ w => evolution d hs Y w v hv⟩

end Curvature.Exterior.PhysicalRays
