import Curvature.Elliptic.Space.Truncation

/-!
# Compact smooth approximation of both derivative orders

The same mollification of the compactly supported truncation approximates
the entire first and second weak derivative tuples in L². The unit
mollifier commutes with their ordered gradients.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Elliptic

open Sobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def classicalHessian (v : Field V) := classicalGradient (classicalGradient v)

theorem classicalGradient_smooth {f : Field V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (classicalGradient f) := by
  refine (contDiff_piLp 2).mpr fun i ↦ ?_
  exact (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

theorem classical_weak_gradient {f : Field V} (hf : ContDiff ℝ ∞ f) :
    WeakGradient ⊤ f (classicalGradient f) :=
  ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _, fun _ ↦
    hasWeakDeriv_of_contDiffOn (hf.of_le (by simp)).contDiffOn _⟩

namespace Truncation

variable [FiniteDimensional ℝ V] {f : Field V} {G : Field (Form V)} {H : Field (Hessian V)}

theorem compact_smooth_pair (hw : WeakGradient ⊤ f G) (hw' : WeakGradient ⊤ G H)
    (hg : MemLp G 2) (hh : MemLp H 2) (hk : HasCompactSupport f)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : Homogeneous.Test V, eLpNorm (classicalGradient φ-G) 2 volume +
      eLpNorm (classicalHessian φ-H) 2 volume < ε := by
  obtain ⟨ρ,_⟩ := exists_unit_mollifier (V := Point)
  have hi : LocallyIntegrable f := locallyIntegrableOn_univ.mp hw.1
  have hr (n : ℕ) : 0 < 1 / ((n:ℝ)+1) := by positivity
  have h₁ := ρ.tendsto_convolve (by norm_num) (by finiteness) hg hr
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h₂ := ρ.tendsto_convolve (by norm_num) (by finiteness) hh hr
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := h₁.add h₂
  rw [zero_add] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let v := ρ.convolve (hr n) f
  have hv : classicalGradient v = ρ.convolve (hr n) G :=
    ρ.gradient_convolve (hr n) hw (hg.locallyIntegrable (by norm_num))
  have hs : classicalHessian v = ρ.convolve (hr n) H := by
    rw [classicalHessian,hv]
    exact ρ.gradient_convolve (hr n) hw' (hh.locallyIntegrable (by norm_num))
  refine ⟨⟨v,ρ.contDiff_convolve (hr n) hi,ρ.compact_convolve (hr n) hk,subset_univ _⟩,?_⟩
  change eLpNorm (classicalGradient v-G) 2 volume + eLpNorm (classicalHessian v-H) 2 volume < ε
  rw [hv,hs]
  exact hn

theorem smooth_pair (hw : WeakGradient ⊤ f G) (hw' : WeakGradient ⊤ G H)
    (hf : MemLp f 6) (hg : MemLp G 2) (hg' : MemLp G 6) (hh : MemLp H 2) :
    ∃ φ : ℕ → Homogeneous.Test V, Tendsto (fun n ↦
      eLpNorm (classicalGradient (φ n)-G) 2 volume +
      eLpNorm (classicalHessian (φ n)-H) 2 volume) atTop (𝓝 0) := by
  let r := radius
  let ε := fun n : ℕ ↦ ENNReal.ofReal (1 / ((n:ℝ)+1))
  have hε (n) : 0 < ε n := ENNReal.ofReal_pos.mpr (by positivity)
  have hε' : Tendsto ε atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using!
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  let A := fun n ↦ truncGradient (r n) f G
  let B := fun n ↦ truncHessian (r n) f G H
  have hA (n) : MemLp (A n) 2 := truncGradient_memLp (radius_pos n) (Or.inl hf) hg
  have hB (n) : MemLp (B n) 2 := hessian_mem (radius_pos n) hf hg' hh
  choose φ hφ using fun n ↦ compact_smooth_pair (hasWeakGradient_truncation hw (r n))
    (hessian_weak (radius_pos n) hf hg hg' hh hw hw') (hA n) (hB n)
    (cutoffR_compact (radius_pos n)).smul_right (hε n)
  have ht := hε'.add (((truncGradient_tendsto (Or.inl hf) hg).comp radius_tendsto).add
    (hessian_limit hf hg' hh))
  simp only [zero_add] at ht
  refine ⟨φ,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) fun n ↦ ?_⟩
  have h₁ := classicalGradient_memLp ((φ n).contDiff.of_le (by simp)) (φ n).hasCompactSupport 2
  have h₂ : MemLp (classicalHessian (φ n)) 2 :=
    classicalGradient_memLp ((classicalGradient_smooth (φ n).contDiff).of_le (by simp))
      (classicalGradient_compact (φ n).hasCompactSupport) _
  have ha := eLpNorm_add_le (h₁.1.sub (hA n).1) ((hA n).1.sub hg.1)
    (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have hb := eLpNorm_add_le (h₂.1.sub (hB n).1) ((hB n).1.sub hh.1)
    (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  rw [sub_add_sub_cancel] at ha hb
  apply (add_le_add ha hb).trans
  rw [add_add_add_comm]
  exact add_le_add_left (hφ n).le _

end Truncation
end Curvature.Elliptic
