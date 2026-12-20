import Curvature.Extension.Classical.Interior.Kernels
import Curvature.Extension.Classical.Interior.Cutoffs

/-!
# Single-scale estimates for the correction

The order-zero estimate holds near the entire closed inner shell.
For all positive orders we keep the coefficient of the highest
source derivative equal to the original local convolution constant.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

theorem initial_extension :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {χ : Radial.Transition} {R E : ℝ}
      {u : X → SourceValue} {v : X → CorrectionValue},
    System χ R E u v → Extends (closure (shellD : Set X)) v (B * E) := by
  obtain ⟨η,hη,hr,ht,c,hc,hs⟩ := initial_cutoff
  obtain ⟨D,hD,hd⟩ := initial_high_bound
  obtain ⟨A,hA,hfar⟩ := kernel_far 0 hc hD
  refine ⟨nearConstant + A, near_ge_one.trans (le_add_of_nonneg_right hA), ?_⟩
  intro χ R E u v h
  let σ : Fin 0 → X := Fin.elim0
  have hσ : UnitDirections σ := fun i => Fin.elim0 i
  have h₁ := localized_near h hη hr ht
  have h₂ := hfar _ _ _ 1 E (localized_smooth χ R h.source (complement_smooth hη))
    (h.localized_integrable (complement_smooth hη) (complement_range hr))
    (h.localized_l1 (complement_smooth hη) (complement_range hr)) κ.smooth
    κ.support κ.plateau hd zero_lt_one le_rfl (localized_separation hs) σ hσ
  have he := h.split_jet σ hη hr ht κ.smooth κ.plateau hc zero_lt_one hs
  have hjet (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (f : X → F) : jet σ f = f :=
    funext fun _ => iteratedFDeriv_zero_apply _
  simp only [hjet,one_pow,inv_one,mul_one] at h₂ he
  rw [add_mul]
  exact (h₁.add h₂).congr he.symm

theorem correction_bound (H : Shell) (χ : Radial.Transition) (m : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R E t s : ℝ} {u : X → SourceValue} {v : X → CorrectionValue},
    System χ R E u v → 0 ≤ t → s ≤ 1 → t < s →
    (∀ n : ℕ, n < m → ∀ σ : Fin n → X, UnitDirections σ →
      lpNorm (jet σ u) 2 (volume.restrict H.larger.carrier) ≤ A * E) →
    ∀ σ : Fin m → X, UnitDirections σ →
    Extends (H.stage t) (jet σ v)
      (nearConstant * lpNorm (jet σ u) 2 (volume.restrict (H.stage s)) +
        B * ((s-t)^(m+3))⁻¹ * E) := by
  obtain ⟨B,hB,hnear⟩ := split_near H χ m hA
  obtain ⟨c,hc,hsep⟩ := H.separation
  obtain ⟨D,hD,hd⟩ := H.high_bound
  obtain ⟨C,hC,hfar⟩ := kernel_far m hc hD
  refine ⟨B+C, add_nonneg hB hC, ?_⟩
  intro R E t s u v h ht hs hts hlow σ hσ
  have hb : 0 < s-t := sub_pos.mpr hts
  have hb' : s-t ≤ 1 := by linarith
  have hη := H.lowCut_smooth t s
  have hr := H.lowCut_range t s
  have hμ := H.highCut_smooth t s
  have hp := H.highCut_one ht hs hts
  have hSG := H.stage_shellG (s := s) ⟨ht.trans hts.le,hs⟩
  have hh := hsep t s ht hs hts
  have h₁ := hnear h ht hs hts hlow σ hσ
  have h₂ := hfar _ _ _ (s-t) E (localized_smooth χ R h.source (complement_smooth hη))
    (h.localized_integrable (complement_smooth hη) (complement_range hr))
    (h.localized_l1 (complement_smooth hη) (complement_range hr)) hμ
    ((H.highCut_support ht hs hts).trans hSG) hp (hd t s ht hs hts) hb hb'
    (localized_separation hh) σ hσ
  have he := h.split_jet σ hη hr ((H.lowCut_support ht hs hts).trans hSG) hμ hp hc hb hh
  exact ((h₁.add h₂).congr he.symm).mono (Subset.refl _) (combine_split hB h.nonneg hb hb')

end Curvature.Extension.Classical.Interior
