import Curvature.Elliptic.GradientEstimates.Flux

/-!
# Differentiating the elliptic equation to arbitrary order

For `st:elliptic:potential-window:gradient` the scalar source has one
fewer derivative than the vector flux. Move the remaining derivative
onto a test in the chosen coordinate, then pass to all energy tests.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.GradientEstimates

open Sobolev Mixed QuotientEnergy

variable {q : Field Mat} {G F U V J : Field Point} {r s : Field ℝ}
    {α η : MultiIndex 3} {D : MultiIndex 3 → Field Point}

theorem derivative_pair {vs : List Point} (hd : HasWeakDeriv volume ⊤ vs U V) (φ : Test ⊤) :
    (∫ x, ⟪V x, classicalGradient φ x⟫) =
      (-1:ℝ) ^ vs.length * (∫ x, ⟪U x, classicalGradient (testD vs φ) x⟫) := by
  rw [pair_test hd.target, pair_test hd.source, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (hd.postcomp (EuclideanSpace.proj i)).equation (testD [axis i] φ)
  rw [← testD_append, testD_perm (show (vs ++ [axis i]).Perm
    ([axis i] ++ vs) from List.perm_append_comm), testD_append] at h
  exact h

theorem scalar_pair {vs : List Point} (hd : HasWeakDeriv volume ⊤ vs r s) (φ : Test ⊤) :
    (∫ x, s x * φ x) = (-1:ℝ) ^ vs.length * (∫ x, r x * testD vs φ x) := by
  have hh := hd.equation φ
  simp only [smul_eq_mul] at hh
  simpa only [mul_comm (s _) _, mul_comm (r _) _] using hh

theorem flux_partial (hq : ContDiff ℝ ∞ q)
    (hG : ∀ γ, Weighted.degree γ ≤ Weighted.degree α → HasWeakPartial ⊤ γ G (D γ)) :
    HasWeakPartial ⊤ α (act q G) (act q (D α) + correction q D α) := by
  rw [← split_expansion]
  exact spatial_leibniz (V:=Mat) (W:=Point) (Z:=Point) (a:=q)
    (DifferenceQuotient.matrixAction 3) hq hG le_rfl

theorem equation_order (he : Equation q G r F) (hq : ContDiff ℝ ∞ q)
    (hG : ∀ γ, Weighted.degree γ ≤ Weighted.degree α → HasWeakPartial ⊤ γ G (D γ))
    (hr : HasWeakPartial ⊤ α r s) (hf : HasWeakPartial ⊤ α F J)
    (ha : MemLp (act q (D α)) 2 volume) (hc : MemLp (correction q D α) 2 volume)
    (hj : MemLp J 2 volume) :
    Equation q (D α) s (J + correction q D α) := by
  intro φ
  have h₁ := derivative_pair (flux_partial hq hG) φ
  have h₂ := derivative_pair hf φ
  have h₃ := scalar_pair hr φ
  have hm := Homogeneous.gradient_mem φ
  rw [pair_add ha hc hm, he, mul_sub, ← h₂, ← h₃] at h₁
  rw [pair_add hj hc hm]
  linarith

theorem energy_order (he : Equation q G r F) (hq : ContDiff ℝ ∞ q)
    (hG : ∀ γ, Weighted.degree γ ≤ Weighted.degree α → HasWeakPartial ⊤ γ G (D γ))
    (k : Index) (hk : α = η + unitIndex k)
    (hr : HasWeakPartial ⊤ η r s) (hf : HasWeakPartial ⊤ α F J)
    (ha : MemLp (act q (D α)) 2 volume) (hc : MemLp (correction q D α) 2 volume)
    (hj : MemLp J 2 volume) (hs : MemLp s 2 volume) (v : DotH1 ℝ ℝ) :
    (∫ x, ⟪act q (D α) x,v.gradient x⟫) =
      -(∫ x, ⟪source k s J q D α x,v.gradient x⟫) := by
  subst α
  have hp := ((mem_along k hs).add hj).add hc
  suffices hh : ∀ φ : Test ⊤, (∫ x,
      ⟪(act q (D (η+unitIndex k)) + source k s J q D (η+unitIndex k)) x,classicalGradient φ x⟫) = 0 by
    have hu := extend_test_identity (ha.add hp) hh v
    rw [pair_add ha hp (Lp.memLp v.gradient)] at hu
    exact eq_neg_of_add_eq_zero_left hu
  intro φ
  have h₁ := derivative_pair ((flux_partial hq hG).perm (Weighted.coordinateDirections_step η k)) φ
  have h₂ := derivative_pair (HasWeakDeriv.perm hf (Weighted.coordinateDirections_step η k)) φ
  have h₃ := scalar_pair hr (testD [axis k] φ)
  have heq : (∫ x, ⟪along k s x, classicalGradient φ x⟫) = ∫ x, s x * testD [axis k] φ x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [along_inner,testD_cons,testD_nil]
    rfl
  have hm := Homogeneous.gradient_mem φ
  rw [pair_add ha hc hm, he, mul_sub, ← h₂, testD_append, List.length_append,
    List.length_singleton,pow_succ,mul_neg_one,neg_mul, ← h₃] at h₁
  rw [source,pair_add ha hp hm,pair_add ((mem_along k hs).add hj) hc hm,
    pair_add (mem_along k hs) hj hm,heq]
  linarith

end Curvature.Elliptic.GradientEstimates
