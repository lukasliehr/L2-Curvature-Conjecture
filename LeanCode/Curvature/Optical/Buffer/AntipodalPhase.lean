import Curvature.Optical.Buffer.ExteriorInput
import Curvature.Optical.PhaseSlab.MetricRule

/-!
# The antipodal partner of an increasing phase

For `st:fm093-2:prepared-buffer`. Joint smoothness in the angle is preserved by the antipodal map
of the sphere. Hence a function `u₊` with `u₋(t,x,ω) = -u₊(t,x,-ω)` on the slab is smooth up to the
caps and is a decreasing phase, `Tu₊ = -|∇u₊| < 0`, when `u₋` is the phase of a buffer slab.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Optical

open Angular (Space Sphere ChartPlane)

/-- Joint smoothness passes to the antipodal angles. -/
theorem NormalizedPhase.SmoothAngles.antipode {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {I : Set ℝ}
    {f : ℝ × X × Sphere → Y} (hf : SmoothAngles I univ f) :
    SmoothAngles I univ (fun z => f (z.1,z.2.1,-z.2.2)) := by
  intro ξ hξ t ht x θ hs _
  let ζ := chartAt ChartPlane (-θ)
  have hζ : ζ ∈ maximalAtlas (𝓡 2) ∞ Sphere := chart_mem_maximalAtlas _
  let W : Set ChartPlane := ξ.target ∩ (fun y => -ξ.symm y) ⁻¹' ζ.source
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun y => -ξ.symm y) ξ.target :=
      continuous_neg.comp_continuousOn ξ.continuousOn_symm
    exact hc.isOpen_inter_preimage ξ.open_target ζ.open_source
  have ha : ContDiffOn ℝ ∞ (fun y => ζ (-ξ.symm y)) W := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ ξ.symm ξ.target :=
      contMDiffOn_symm_of_mem_maximalAtlas hξ
    have h2 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ ζ ζ.source := contMDiffOn_of_mem_maximalAtlas hζ
    have h3 : ContMDiff (𝓡 2) (𝓡 2) ∞ (Neg.neg : Sphere → Sphere) := contMDiff_neg_sphere
    exact h2.comp ((h3.comp_contMDiffOn h1).mono inter_subset_left) inter_subset_right
  have hw : ξ θ ∈ W := by
    refine ⟨ξ.map_source hs,?_⟩
    change -ξ.symm (ξ θ) ∈ ζ.source
    rw [ξ.left_inv hs]
    exact mem_chart_source _ _
  have ho : IsOpen {z : ℝ × X × ChartPlane | z.2.2 ∈ W} :=
    hW.preimage (continuous_snd.comp continuous_snd)
  have hg := hf ζ hζ t ht x (-θ) (mem_chart_source _ _) (mem_univ _)
  have hb : ContDiffOn ℝ ∞ (fun z : ℝ × X × ChartPlane => (z.1,z.2.1,ζ (-ξ.symm z.2.2)))
      {z | z.2.2 ∈ W} :=
    contDiffOn_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      (ha.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun _ h => h))
  have h := Slab.Germ.precomp (I := I)
    (a := fun z : ℝ × X × ChartPlane => (z.1,z.2.1,ζ (-ξ.symm z.2.2))) (p := (t,x,ξ θ))
    (f := fun z : ℝ × X × ChartPlane => f (z.1,z.2.1,ζ.symm z.2.2))
    (by simpa only [ξ.left_inv hs] using hg) ho hw hb fun p hp => ⟨hp.1,mem_univ _⟩
  refine h.congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hw)] with z hz
  change f (z.1,z.2.1,ζ.symm (ζ (-ξ.symm z.2.2))) = f (z.1,z.2.1,-ξ.symm z.2.2)
  rw [ζ.left_inv hz.2]

namespace Buffer.BufferSlab

open NormalData (Family Model)

variable {S Λ t : ℝ} (B : BufferSlab S Λ) {v : Family}
    (h : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere), B.u (t,x,θ) = -v (t,x,-θ))
include h

theorem partner_apply (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    v (t,x,θ) = -B.u (t,x,-θ) := by rw [h t ht,neg_neg,neg_neg]

/-- The antipodal partner is smooth in all variables, up to both caps. -/
theorem partner_smooth : Slab.SmoothParam Model (Icc 0 S) v := by
  have h1 := (NormalData.param_iff_angles.mp B.u_smooth).antipode
  refine NormalData.param_iff_angles.mpr ((h1.map contDiff_neg).congr isOpen_univ ?_)
  exact fun t ht x θ _ => B.partner_apply h ht x θ

theorem partner_grad (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    B.slab.grad (t,x) (fun q => v (q.1,q.2,θ)) = -B.phase.gradU (t,x) (-θ) :=
  B.slab.grad_neg fun y => B.partner_apply h ht y θ

theorem partner_rate (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    B.slab.rate (t,x) (fun q => v (q.1,q.2,θ)) =
      -B.slab.rate (t,x) (fun q => B.u (q.1,q.2,-θ)) := by
  have h1 : derivWithin (fun s => v (s,x,θ)) (Icc 0 S) t =
      -derivWithin (fun s => B.u (s,x,-θ)) (Icc 0 S) t := by
    rw [derivWithin_congr (fun s hs => B.partner_apply h hs x θ) (B.partner_apply h ht x θ)]
    exact derivWithin.fun_neg
  exact (congrArg ((B.slab.n (t,x))⁻¹ * ·) h1).trans (mul_neg _ _)

/-- The antipodal partner is a decreasing phase, `Tu₊ = -|∇u₊| < 0`. -/
theorem partner_phase (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    B.slab.rate (t,x) (fun q => v (q.1,q.2,θ)) =
      -B.slab.length (t,x) (B.slab.grad (t,x) fun q => v (q.1,q.2,θ)) ∧
    B.slab.rate (t,x) (fun q => v (q.1,q.2,θ)) < 0 := by
  rw [B.partner_grad h ht,B.partner_rate h ht]
  refine ⟨congrArg Neg.neg ?_,neg_neg_of_pos (B.phase.positive (t,x) ht (-θ) (mem_univ _))⟩
  exact (B.phase.equation (t,x) ht (-θ) (mem_univ _)).trans (B.length_neg _).symm

end Buffer.BufferSlab
end Curvature.Optical
