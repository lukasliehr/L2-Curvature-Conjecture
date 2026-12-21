import Curvature.ClassicalLapse.NormalFields.Joint
import Curvature.ClassicalLapse.Family

/-!
# Family regularity on any nondegenerate closed subinterval

All spatial derivatives are ordinary derivatives on the open
chart. Only the time derivative is taken within the interval.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X)

variable {U : Set X} {K : Set ℝ} (hK : UniqueDiffOn ℝ K) (hU : IsOpen U)
    {f : ℝ → X → ℝ} (hf : ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) (K ×ˢ U))

include hK hU hf

theorem directional_joint (l : List X) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => Sobolev.directional l (f z.1) z.2) (K ×ˢ U) := by
  induction l with
  | nil => exact hf
  | cons v l ih =>
    let g (z : ℝ × X) := Sobolev.directional l (f z.1) z.2
    have hg : ContDiffOn ℝ ∞ g (K ×ˢ U) := ih
    refine ((hg.fderivWithin (hK.prod hU.uniqueDiffOn)
      (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply (contDiffOn_const (c := ((0:ℝ),v)))).congr ?_
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    have h := (hg.differentiableOn (by simp) (s,x) ⟨hs,hx⟩).hasFDerivWithinAt
    have he := ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)).hasFDerivWithinAt (s := U)
    have hm : MapsTo (fun y : X => (s,y)) U (K ×ˢ U) := fun _ hy => ⟨hs,hy⟩
    have hd := h.comp x he hm
    exact DFunLike.congr_fun (hd.hasFDerivAt (hU.mem_nhds hx)).fderiv v

theorem time_of_joint : TimeRegular K U f := by
  have ha (β : Weighted.Index) :
      ContDiffOn ℝ ∞ (fun z : ℝ × X => Extension.Classical.classicalPartial β (f z.1) z.2)
        (K ×ˢ U) :=
    directional_joint hK hU hf _
  refine ⟨fun β => (ha β).continuousOn,fun β => ?_⟩
  let g (z : ℝ × X) := Extension.Classical.classicalPartial β (f z.1) z.2
  have h (s : ℝ) (hs : s ∈ K) (x : X) (hx : x ∈ U) :
      HasDerivWithinAt (fun r => Extension.Classical.classicalPartial β (f r) x)
        (fderivWithin ℝ g (K ×ˢ U) (s,x) (1,0)) K s := by
    have hd := ((ha β).differentiableOn (by simp) (s,x) ⟨hs,hx⟩).hasFDerivWithinAt
    have ht := ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x)).hasDerivWithinAt (s := K)
    have hm : MapsTo (fun r : ℝ => (r,x)) K (K ×ˢ U) := fun _ hr => ⟨hr,hx⟩
    exact hd.comp_hasDerivWithinAt s ht hm
  refine ⟨fun x hx s hs => (h s hs x hx).differentiableWithinAt,?_⟩
  exact (((ha β).continuousOn_fderivWithin (hK.prod hU.uniqueDiffOn) (by simp)).clm_apply
    (continuousOn_const (c := ((1:ℝ),(0:X))))).congr (fun z hz =>
      (h z.1 hz.1 z.2 hz.2).derivWithin (hK _ hz.1))

end Curvature.ClassicalLapse
