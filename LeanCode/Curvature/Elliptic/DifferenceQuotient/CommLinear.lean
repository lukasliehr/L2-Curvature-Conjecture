import Curvature.Elliptic.DifferenceQuotient.Uniform

/-!
# Local linearity of the differentiated commutator

Step 1 of `st:cz-b:difference-quotient`. The two fields agree with
their zero extensions only on the chosen compact neighbourhood.
The differentiated coefficient is used only inside the open domain.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient
open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {x : Domain d}
    {q : Domain d → Coefficient d} {G : Domain d → Domain d}
    (ρ : Mollifier (Domain d)) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)

variable {W : Domain d → Domain d}

theorem field_smooth (hq : ContDiffOn ℝ ∞ q Ω) (hg : ContDiff ℝ ∞ G) :
    ContDiffOn ℝ ∞ (applyField q G) Ω :=
  ((matrixAction d).contDiff.comp_contDiffOn hq).clm_apply hg.contDiffOn

theorem regularize_smooth (hA : IsCompact A) (hg : MemLp G 2 (volume.restrict A)) (n : ℕ) :
    ContDiff ℝ ∞ (regularize ρ hε A G n) :=
  ρ.contDiff_convolve (hε n)
    (((memLp_indicator_iff_restrict hA.measurableSet).mpr hg).locallyIntegrable (by norm_num))

theorem regularize_sub (hA : IsCompact A) (hg : MemLp G 2 (volume.restrict A))
    (hw : MemLp W 2 (volume.restrict A)) (n : ℕ) :
    regularize ρ hε A (G-W) n = regularize ρ hε A G n - regularize ρ hε A W n := by
  funext x
  have hi {V : Domain d → Domain d} (hv : MemLp V 2 (volume.restrict A)) :=
    ρ.integrable_convolution (hε n)
      (((memLp_indicator_iff_restrict hA.measurableSet).mpr hv).locallyIntegrable (by norm_num)) x
  have he : A.indicator (G-W) = A.indicator G - A.indicator W := by
    funext y
    by_cases hy : y ∈ A <;> simp [hy]
  simp only [regularize, Mollifier.convolve, he, Pi.sub_apply, smul_sub]
  exact integral_sub (hi hg) (hi hw)

theorem divergence_sub (hg : ContDiffOn ℝ ∞ G Ω) (hw : ContDiffOn ℝ ∞ W Ω) (hx : x ∈ Ω) :
    divergence (G-W) x = divergence G x - divergence W x := by
  have hn := Ω.isOpen.mem_nhds hx
  have h₁ := (hg.contDiffAt hn).differentiableAt (by simp)
  have h₂ := (hw.contDiffAt hn).differentiableAt (by simp)
  rw [divergence, divergence, divergence, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [coord, fderiv_sub h₁ h₂]; rfl

theorem commutator_smooth (hq : ContDiffOn ℝ ∞ q Ω) (hA : IsCompact A) (hs : A ⊆ Ω)
    (hg : MemLp G 2 (volume.restrict A)) (n : ℕ) :
    ContDiffOn ℝ ∞ (commutator ρ hε A q G n) Ω :=
  (divergence_smooth (field_smooth hq (regularize_smooth ρ hε hA hg n))).sub
    (divergence_smooth (regularize_smooth ρ hε hA (applyField_mem hq hA hs hg) n).contDiffOn)

theorem commutator_sub (hq : ContDiffOn ℝ ∞ q Ω) (hA : IsCompact A) (hs : A ⊆ Ω)
    (hg : MemLp G 2 (volume.restrict A)) (hw : MemLp W 2 (volume.restrict A)) (n : ℕ) :
    EqOn (commutator ρ hε A q (G-W) n)
      (commutator ρ hε A q G n - commutator ρ hε A q W n) Ω := by
  have hl (U V : Domain d → Domain d) : applyField q (U-V) = applyField q U - applyField q V := by
    funext y
    simp only [applyField, Pi.sub_apply, map_sub]
  have hg' := applyField_mem hq hA hs hg
  have hw' := applyField_mem hq hA hs hw
  intro x hx
  simp only [commutator, regularize_sub ρ hε hA hg hw, hl,
    regularize_sub ρ hε hA hg' hw', Pi.sub_apply]
  rw [divergence_sub (field_smooth hq (regularize_smooth ρ hε hA hg n))
    (field_smooth hq (regularize_smooth ρ hε hA hw n)) hx,
    divergence_sub (regularize_smooth ρ hε hA hg' n).contDiffOn
      (regularize_smooth ρ hε hA hw' n).contDiffOn hx]
  ring

end Curvature.Elliptic.DifferenceQuotient
