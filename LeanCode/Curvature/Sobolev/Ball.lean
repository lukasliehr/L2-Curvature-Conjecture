import Curvature.Sobolev.Ball.Bounds
import Curvature.Sobolev.PhysicalInterpolation

/-!
# Embeddings and interpolation on balls

Corollary 4.37 (`st:fourier:ball-sobolev`). The zero, first and second
order bounds use the same extension. The interpolation estimate is
obtained by restricting its gradient. The proof does not differentiate the
extension by zero.
-/

open Filter MeasureTheory Metric Set Finset TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Sobolev.Ball

open Curvature.Extension.Ball.Density

variable {E : Type*} [NormedAddCommGroup E]
    {f u : X → E} {G G' : X → Gradient 3 E} {T T' : X → Hessian 3 E}
    {R : ℝ} {c : X}

theorem size_mono {Ω : Region} (he : f =ᵐ[volume.restrict (Ω : Set X)] u)
    (hu : MemLp u 2 (volume.restrict ((⊤ : Region) : Set X))) : size Ω f ≤ size ⊤ u := by
  rw [size_congr he, size, size]
  exact ENNReal.toReal_mono hu.2.ne (eLpNorm_mono_measure _ (Measure.restrict_mono_set _
    (show (Ω : Set X) ⊆ ((⊤ : Region) : Set X) from subset_univ _)))

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem restrict_one {Ω : Region} (hf : OrderedData Ω 2 2 f G T)
    (hu : OrderedData ⊤ 2 2 u G' T') (he : u =ᵐ[volume.restrict (Ω : Set X)] f) :
    Q Ω 1 f G T ≤ Q ⊤ 1 u G' T' := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hg (i) := (((hu.gradient (by decide)).2 i).restrict (le_top : Ω ≤ ⊤)).eq_of_source
    ((hf.gradient (by decide)).2 i) he
  have ht : G' =ᵐ[volume.restrict (Ω : Set X)] G := by
    filter_upwards [ae_all_iff.mpr hg] with x hx using PiLp.ext fun i => hx i
  simp only [Q, if_pos (le_refl 1), if_neg (by decide : ¬2 ≤ 1), add_zero]
  exact Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (size_nonneg _ _) (size_mono he.symm hu.value) _)
    (pow_le_pow_left₀ (size_nonneg _ _) (size_mono ht.symm hu.first) _))

theorem whole_interpolation (hu : OrderedData ⊤ 2 2 u G T)
    (v : Hs.realSpace 2 3 E) (hv : ⇑(Hs.realPhysical (by norm_num) v) =ᵐ[volume] u) :
    Q ⊤ 1 u G T ≤ Real.sqrt (size ⊤ u) * Real.sqrt ‖v‖ := by
  have hl (m : ℕ) (hm : m ≤ 1) : OrderedData ⊤ m 2 u G T :=
    ⟨hu.value,hu.first,hu.second,fun _ => hu.gradient (by decide),fun _ => hu.hessian le_rfl⟩
  obtain ⟨a,ha,ha'⟩ := class_low (hl 0 (by decide)) (by decide)
  obtain ⟨b,hb,hb'⟩ := class_low (hl 1 le_rfl) le_rfl
  have ht := interpolation_base (Nat.cast_nonneg 0) (by norm_num : (0:ℝ) ≤ 2)
    (Nat.cast_nonneg 1) (by norm_num) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (by norm_num [blend]) a v b ha hv hb
  rw [ha', hb', show (1:ℝ)-1/2=1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at ht
  simpa only [Q, not_le.mpr (by decide : 0 < 1), not_le.mpr (by decide : 0 < 2), if_false,
    add_zero, Real.sqrt_sq (size_nonneg _ _)] using ht

theorem interpolation (hr : 0 < R) (h : OrderedData (region c R) 2 2 f G T) :
    Q (region c R) 1 f G T ≤ Real.sqrt (M₀ * A R) * Real.sqrt (size (region c R) f) *
      Real.sqrt (Q (region c R) 2 f G T) := by
  obtain ⟨G',T',hh,u,hu,hb⟩ := extend_two hr h
  have h₀ := (χ.extend_bound (c := c) hr (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (by simp) h.value.1).2
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.value.2.ne) h₀
  erw [ENNReal.toReal_mul, ENNReal.toReal_ofReal M₀_pos.le] at ht
  have he : size ⊤ (χ.extend c R f) ≤ M₀ * size (region c R) f := by
    rw [size_top]; exact ht
  refine (restrict_one h hh (extend_ae c R f)).trans ((whole_interpolation hh u hu).trans
    ((mul_le_mul (Real.sqrt_le_sqrt he) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_))
  rw [Real.sqrt_mul M₀_pos.le, Real.sqrt_mul (A_pos hr).le, Real.sqrt_mul M₀_pos.le]
  ring

/-- For order one no hypothesis on a Hessian is needed. -/
theorem first_order (hr : 0 < R)
    (hf : MemLp f 2 (volume.restrict (ball c R)))
    (hg : MemLp G 2 (volume.restrict (ball c R)))
    (hw : HasWeakGradient (region c R) f G) :
    let N := Q (region c R) 1 f G 0
    (MemLp f 6 (volume.restrict (ball c R)) ∧
      eLpNorm f 6 (volume.restrict (ball c R)) ≤ ENNReal.ofReal (S₃ * B R * N)) ∧
    (MemLp f 3 (volume.restrict (ball c R)) ∧
      eLpNorm f 3 (volume.restrict (ball c R)) ≤ ENNReal.ofReal (Real.sqrt (S₃ * B R) * N)) := by
  have hh : OrderedData (region c R) 1 2 f G 0 :=
    ⟨hf,hg,MemLp.zero,fun _ => hw,fun h => (by omega)⟩
  exact ⟨six hr hh,three hr hh⟩

theorem second_order (hr : 0 < R) (h : OrderedData (region c R) 2 2 f G T) :
    (∃ v : X → E, Continuous v ∧ v =ᵐ[volume.restrict (ball c R)] f ∧
      ∀ x, ‖v x‖ ≤ (embeddingConstant 3 2).toReal * A R * Q (region c R) 2 f G T) ∧
    Q (region c R) 1 f G T ≤ Real.sqrt (M₀ * A R) * Real.sqrt (size (region c R) f) *
      Real.sqrt (Q (region c R) 2 f G T) :=
  ⟨continuous_representative hr h, interpolation hr h⟩

end Curvature.Sobolev.Ball
