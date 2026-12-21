import Curvature.Sharp.Resolution.Slab
import Curvature.Sharp.Kernels.Gradient
import Curvature.Sharp.Kernels.Divergence
import Curvature.Fourier.ProductL2

/-!
# Slab representatives for a single localized block

Step 2 of Lemma 23.18 (`sc:sharp:single-block`). Select joint
representatives after applying the bounded spatial operators.
No representative is differentiated in time.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Sharp.SingleBlock
open Sobolev (L2Class Gradient axis classicalGradient)
open Fourier.ProductL2 (slice coe_slice)
local instance : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
  (Fourier.separable_euclidean_L2 2 ℝ).1
variable {T : ℝ} {N j : ℕ} {u : ℝ × X → ℂ}

theorem slice_length (hu : MemLp u 2 (slab T)) (hl : SlabLocalized T N j u) :
    MemLp (slice volume u) 2 (time T) ∧
      eLpNorm (slice volume u) 2 (time T) = eLpNorm u 2 (slab T) := by
  let v := hu.1.mk u
  have he : u =ᵐ[(time T).prod volume] v := hu.1.ae_eq_mk
  obtain ⟨hm,hv⟩ := Fourier.ProductL2.mem_slice hu.1.stronglyMeasurable_mk (hu.ae_eq he)
  have he' : slice volume u =ᵐ[time T] slice volume v := by
    filter_upwards [hl.slice,Measure.ae_ae_of_ae_prod he] with t ht heq
    have heq : (fun y => u (t,y)) =ᵐ[volume] fun y => v (t,y) := heq
    exact (Fourier.ProductL2.slice_of_ae (heq.symm.trans (coe_slice ht.1).symm)).symm
  exact ⟨hm.ae_eq he'.symm,(eLpNorm_congr_ae he').trans
    (hv.trans (eLpNorm_congr_ae he.symm))⟩

theorem joint_operator (hu : MemLp u 2 (slab T)) (hl : SlabLocalized T N j u)
    (L : L2Class 2 ℂ →L[ℂ] L2Class 2 (Gradient 2 ℂ)) {C : ℝ} (hc : ‖L‖ ≤ C) :
    ∃ D : ℝ × X → Gradient 2 ℂ, MemLp D 2 (slab T) ∧
      eLpNorm D 2 (slab T) ≤ ENNReal.ofReal C * eLpNorm u 2 (slab T) ∧
      ∀ᵐ t ∂time T, (fun x => D (t,x)) =ᵐ[volume] L (slice volume u t) := by
  obtain ⟨hm,he⟩ := slice_length hu hl
  obtain ⟨D,hD,hd⟩ := Fourier.ProductL2.joint_ae
    (L.continuous.comp_aestronglyMeasurable hm.1)
  have hn := Fourier.ProductL2.norm_eq hD hd
  have hb : eLpNorm D 2 (slab T) ≤ ENNReal.ofReal C * eLpNorm u 2 (slab T) := by
    rw [← he,slab,hn]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun _ => L.le_of_opNorm_le hc _) 2
  exact ⟨D,⟨hD.aestronglyMeasurable,hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    hu.2)⟩,hb,hd⟩

theorem low_rep (hu : MemLp u 2 (slab T)) (hl : SlabLocalized T N j u) :
    ∃ (b : ℝ → ℝ) (D : ℝ × X → Gradient 2 ℂ), MemLp b 2 (time T) ∧
      eLpNorm b 2 (time T) = eLpNorm u 2 (slab T) ∧ MemLp D 2 (slab T) ∧
      eLpNorm D 2 (slab T) ≤ ENNReal.ofReal (kernelConstant N * scale j) * eLpNorm u 2 (slab T) ∧
      ∀ᵐ t ∂time T, ∃ L : X → ℂ, ContDiff ℝ ∞ L ∧ (fun x => u (t,x)) =ᵐ[volume] L ∧
        (fun x => D (t,x)) =ᵐ[volume] classicalGradient L ∧
        ∀ x, ‖L x‖ ≤ kernelConstant N * scale j * b t := by
  obtain ⟨hm,he⟩ := slice_length hu hl
  obtain ⟨D,hD,hb,hd⟩ := joint_operator hu hl _ (norm_bandGradient N j ℂ)
  refine ⟨fun t => ‖slice volume u t‖,D,hm.norm,(eLpNorm_norm _).trans he,hD,hb,?_⟩
  filter_upwards [hd,hl.slice] with t ht hh
  exact ⟨rep (slice volume u t),hh.2.rep_smooth,
    (coe_slice hh.1).symm.trans hh.2.rep_ae.symm,ht.trans hh.2.gradient_ae.symm,hh.2.rep_bound⟩

theorem high_rep (hu : MemLp u 2 (slab T)) (hl : SlabLocalized T N j u) (hj : 0 < j) :
    ∃ W : ℝ × X → Gradient 2 ℂ, MemLp W 2 (slab T) ∧
      eLpNorm W 2 (slab T) ≤ ENNReal.ofReal (kernelConstant N) * eLpNorm u 2 (slab T) ∧
      ∀ᵐ t ∂time T, ∃ V : X → Gradient 2 ℂ, ContDiff ℝ ∞ V ∧
        (fun x => W (t,x)) =ᵐ[volume] V ∧
        ∀ᵐ x ∂volume, (∑ i, fderiv ℝ V x (axis i) i) = (scale j : ℂ) * u (t,x) := by
  obtain ⟨W,hW,hb,hw⟩ := joint_operator hu hl _ (norm_inverseDeriv N j)
  refine ⟨W,hW,hb,?_⟩
  filter_upwards [hw,hl.slice] with t ht hh
  have hs := localized_inverseDeriv N j (slice volume u t)
  refine ⟨rep _,hs.rep_smooth,ht.trans hs.rep_ae.symm,?_⟩
  filter_upwards [hh.2.rep_ae.trans (coe_slice hh.1)] with x hx
  rw [hh.2.divergence hj,hx]

end Curvature.Sharp.SingleBlock
