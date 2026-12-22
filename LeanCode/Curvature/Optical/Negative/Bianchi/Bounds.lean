import Curvature.Optical.Negative.Bianchi.Bounds.Terms

/-!
# Geometric Bianchi error bound

Lemma 73.7 (`st:mainresultpres:retained-null:bianchi`). The four
coefficients are bounded separately before factoring out the common
constant 4. The acceleration uses the slice norm of the logarithmic
lapse gradient.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative

open NormalFoliation

private theorem combine {χ k a ζ τ d shear incoming α β ρ σ β' : ℝ}
    (hc : 0 ≤ χ) (hk : 0 ≤ k) (ha : 0 ≤ a) (hz : 0 ≤ ζ)
    (ht : |τ| ≤ Real.sqrt 2 * χ) (hd : |d| ≤ k + a)
    (hs : shear ≤ χ + 2 * k) (hi : incoming ≤ k + a)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβ' : 0 ≤ β') :
    |d - τ| * β' + 2 * (shear * β) + (3 * |ρ|) * incoming + (3 * |σ|) * incoming ≤
      4 * (χ + k + a + ζ) * (α + β + |ρ| + |σ| + β') := by
  let c := 4 * (χ + k + a + ζ)
  have hc' : 0 ≤ c := by unfold c; positivity
  have ht' := ht.trans (mul_le_mul_of_nonneg_right
    (by rw [Real.sqrt_le_iff]; norm_num : Real.sqrt 2 ≤ 2) hc)
  have h₁ : |d - τ| ≤ c := (abs_sub _ _).trans (by unfold c; linarith)
  have h₂ : 2 * shear ≤ c := by unfold c; linarith
  have h₃ : 3 * incoming ≤ c := by unfold c; linarith
  have h₄ (x : ℝ) : 3 * |x| * incoming ≤ c * |x| := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₃ (abs_nonneg x)
  rw [← mul_assoc 2 shear]
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ hβ')
    (mul_le_mul_of_nonneg_right h₂ hβ)) (h₄ ρ)) (h₄ σ)).trans ?_
  change _ ≤ c * _
  linarith only [mul_nonneg hc' hα]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) (o : f.Oriented) {p : I × M}

theorem bianchiError_bound (hp : p ∈ O) :
    f.screenNorm (f.bianchiError o) p ≤
      4 * (f.screenNorm f.chi p + f.spatialNorm p (Tensor.ofFormField (a.second p.1) p.2) +
        Real.sqrt (a.h p.1 p.2 (Phase.logGradient a p) (Phase.logGradient a p)) +
        f.screenNorm f.zeta p) *
      (f.screenNorm f.alpha p + f.screenNorm f.beta p + |f.rho p| + |f.sigmaField o p| +
        f.screenNorm f.betaBar p) := by
  obtain ⟨F⟩ := Bianchi.Frame.exists_frame f o hp
  exact F.norm_error.trans (combine (f.screenNorm_nonneg f.chi p) (f.kNorm_nonneg p)
    (f.aNorm_nonneg p) (f.screenNorm_nonneg f.zeta p) (F.norm_trace f.chi) F.norm_d
    F.norm_shear F.norm_zetaBar (f.screenNorm_nonneg f.alpha p)
    (f.screenNorm_nonneg f.beta p) (f.screenNorm_nonneg f.betaBar p))

end Curvature.Optical.Negative
