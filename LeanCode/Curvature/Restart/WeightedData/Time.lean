import Curvature.Restart.WeightedData.Joint

/-!
# Time derivative of the compact energy

The time interval can be half open. The support of the multiplier
is compact in the spatial exterior and is fixed in time.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def densityRate (g k : ℝ → X → Mat) (m : X → ℝ) (t : ℝ) (x : X) :=
  derivWithin (fun s => density (g s) (k s) m x) (Ici 0) t

section Local
variable {R A : ℝ} {m : X → ℝ} {x : X}

theorem density_off (g k : X → Mat) (hx : x ∉ tsupport m) :
    density g k m x = 0 := by
  simp [density,ζ,image_eq_zero_of_notMem_tsupport hx]

theorem densityRate_off (g k : ℝ → X → Mat) (t : ℝ) (hx : x ∉ tsupport m) :
    densityRate g k m t x = 0 := by
  unfold densityRate
  simp only [density_off _ _ hx,derivWithin_fun_const,Pi.zero_apply]

theorem compact_eq {f : X → ℝ} (hm : Multiplier R A m) (hz : ∀ x ∉ tsupport m, f x = 0) :
    (∫ x in tsupport m, f x) = ∫ x, f x ∂vol (exterior R) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero hz).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (exterior R : Set X))
      (fun x hx => hz x fun h => hx (hm.support h))).symm

end Local

variable {R Λ M b t A : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {m : X → ℝ} {x : X}

namespace Evolution
variable (h : Evolution R Λ M b g k n)
include h


theorem energy_time (hm : Multiplier R A m) (ht : t ∈ Ico 0 b) :
    HasDerivWithinAt (fun s => energy R (g s) (k s) m)
      (∫ x, densityRate g k m t x ∂vol (exterior R)) (Ici 0) t := by
  let f := fun s => density (g s) (k s) m
  have hh : Joint (Ico 0 b) R f := h.density_joint hm
  have hs : Ico 0 b ×ˢ tsupport m ⊆ Ico 0 b ×ˢ (exterior R : Set X) :=
    Set.prod_mono Subset.rfl hm.support
  have hd := hasDerivWithinAt_setIntegral_compact (μ := volume) (convex_Ico (0:ℝ) b)
    (show IsCompact (tsupport m) from hm.compact)
    (hh.continuous.mono hs) (hh.time.continuous.mono hs)
    (fun s h' x hx => (hh.has_time h' (hm.support hx)).mono Ico_subset_Ici_self) ht
  change HasDerivWithinAt (fun s => ∫ x in tsupport m, density (g s) (k s) m x)
    (∫ x in tsupport m, densityRate g k m t x) (Ico 0 b) t at hd
  have he (s : ℝ) := compact_eq hm (f := density (g s) (k s) m) (fun _ hx => density_off _ _ hx)
  have he' := compact_eq hm (f := densityRate g k m t) (fun _ hx => densityRate_off _ _ _ hx)
  simp only [he,he'] at hd
  exact hd.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)))

theorem integrable_rate (hm : Multiplier R A m) (ht : t ∈ Ico 0 b) :
    Integrable (densityRate g k m t) (vol (exterior R)) := by
  have hc : ContinuousOn (densityRate g k m t) (exterior R) :=
    ((h.density_joint hm).time.continuous).comp
      (f := fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx => ⟨ht,hx⟩
  exact integrable_supported hc ⟨_,hm.compact,hm.support,fun _ _ => densityRate_off g k t⟩

end Evolution
end Curvature.Restart.Exterior
