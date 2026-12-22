import Curvature.Elliptic.Flat.Harmonic

/-!
# Curl-free fields with zero divergence

Lemma `st:fd172-1:flat-uniqueness`. Weak identities are tested on real compact smooth
functions. Commuting two derivatives of a test reduces each component to the scalar
uniqueness lemma.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Elliptic.Flat
open CZ
open Sobolev (axis)

/-- Vector fields with Euclidean fibres. -/
abbrev Field := X → X

/-- The weak equation `div Z = f`. -/
def Divergence (Z : Field) (f : X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, ∑ a, Z x a * D a φ x = -∫ x, f x * φ x

/-- The weak equation `div Z = div B`. -/
def SameDivergence (Z B : Field) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, ∑ a, Z x a * D a φ x = ∫ x, ∑ a, B x a * D a φ x

/-- Weakly curl-free fields. -/
def CurlFree (Z : Field) : Prop :=
  ∀ (a c : Fin 3) (φ : X → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, Z x c * D a φ x = ∫ x, Z x a * D c φ x

theorem D_comm {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (a c : Fin 3) : D a (D c φ) = D c (D a φ) := by
  funext x
  have hs := (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by
    simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hc := hφ.fderiv_right (m := ∞) (by simp)
  have he (i j : Fin 3) : D i (D j φ) x = fderiv ℝ (fderiv ℝ φ) x (axis i) (axis j) := by
    have hd := (hc.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (axis j : X) x)
    refine (DFunLike.congr_fun hd.fderiv (axis i)).trans ?_
    simp
  rw [he,he,hs.eq]

variable {p r : ℝ}

theorem pair_integrable {Z : Field} (hp : 1 ≤ p) (hZ : MemLp Z (ENNReal.ofReal p) volume)
    (a : Fin 3) {g : X → ℝ} (hg : Continuous g) (hk : HasCompactSupport g) :
    Integrable (fun x => Z x a * g x) volume := by
  have h : LocallyIntegrable (fun x => Z x a) volume :=
    (hZ.eval_piLp a).locallyIntegrable (ENNReal.one_le_ofReal.mpr hp)
  simpa only [smul_eq_mul,mul_comm] using h.integrable_smul_left_of_hasCompactSupport hg hk

/-- Curl-free fields of `L^p + L^r` with zero divergence vanish. -/
theorem curl_uniqueness (hp : 1 < p) (hr : 1 < r) {Y₁ Y₂ : Field}
    (h₁ : MemLp Y₁ (ENNReal.ofReal p) volume) (h₂ : MemLp Y₂ (ENNReal.ofReal r) volume)
    (hd : Divergence (fun x => Y₁ x + Y₂ x) 0) (hc : CurlFree (fun x => Y₁ x + Y₂ x)) :
    (fun x => Y₁ x + Y₂ x) =ᵐ[volume] 0 := by
  have h (c : Fin 3) : (fun x => Y₁ x c + Y₂ x c) =ᵐ[volume] 0 := by
    refine harmonic hp hr (h₁.eval_piLp c) (h₂.eval_piLp c) fun φ hφ hk => ?_
    have hi (a b e : Fin 3) : Integrable (fun x => (Y₁ x + Y₂ x) a * D b (D e φ) x) volume := by
      have hs := (D_smooth b (D_smooth e hφ)).continuous
      have hs' := D_support b (D_support e hk)
      refine ((pair_integrable hp.le h₁ a hs hs').add (pair_integrable hr.le h₂ a hs hs')).congr
        (.of_forall fun x => ?_)
      exact (add_mul _ _ _).symm
    have hz := hd (D c φ) (D_smooth c hφ) (D_support c hk)
    simp only [Pi.zero_apply,zero_mul,integral_zero,neg_zero] at hz
    rw [integral_finsetSum _ fun a _ => hi a a c] at hz
    have he : (fun x => (Y₁ x c + Y₂ x c) * laplacian φ x) =
        fun x => ∑ a, (Y₁ x + Y₂ x) c * D a (D a φ) x := by
      funext x
      rw [laplacian,Finset.mul_sum]
      rfl
    rw [he,integral_finsetSum _ fun a _ => hi c a a,← hz]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc a c (D a φ) (D_smooth a hφ) (D_support a hk),D_comm hφ c a]
  filter_upwards [ae_all_iff.mpr h] with x hx
  ext c
  exact hx c

end Curvature.Elliptic.Flat
