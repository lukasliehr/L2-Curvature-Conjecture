import Curvature.DivCurl.Recovery.FiniteCutoff
import Curvature.DivCurl.Recovery.Sobolev
import Curvature.DivCurl.Integrability
import Curvature.DivCurl.Exhaustion

/-!
# The geometric cutoff step

For Step 1 of `st:a21-intrinsic-recovery:bounds`, the tensors in a
finite list may have different ranks, including zero. Compact support
gives finite weighted derivative norms. The cutoff Sobolev estimate
then supplies the uniform sixth norm input to scalar absorption.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.DivCurl.Recovery
open Harmonic (X)

universe u k
local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type u} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {r S N : ℝ} {κ : Type k} {p : κ → M}
    (h : Sequence.ControlledCover.{u,0,0,k} hg r S N p)
    (c : hg.CutoffSequence)

local notation "μ" => hg.spatialVolume b₀

section Family

variable {J : Type*} [Fintype J] {d : J → ℕ} (V : ∀ i, Tensor.Field X M 0 (d i))
local notation "G" => (fun i x => hg.tensorNorm
  (Tensor.covariantDerivative Initial.basis hg.toSmoothMetric (V i) x))
local notation "z" => (fun x => ∑ i, hg.tensorNorm (V i x))

include h in
theorem tensor_cutoff (hV : ∀ i, Tensor.RegularOn Initial.basis ∞ (V i) univ)
    {Z C : ℝ} (hZ : 0 ≤ Z) (hz : eLpNorm z 2 μ ≤ ENNReal.ofReal Z)
    (ha : ∀ᶠ n in atTop, cutoffSum μ (c.χ n) G ^ 2 ≤ C *
      (1 + (eLpNorm (c.χ n * z) 4 μ).toReal ^ 2 + cutoffSum μ (c.χ n) G)) :
    let B := ENNReal.ofReal (listBound (Fintype.card J) (S * Real.sqrt N) (1 + r⁻¹) Z C)
    (∀ i, eLpNorm (G i) 2 μ ≤ B) ∧ eLpNorm z 6 μ ≤ B ∧ eLpNorm z 4 μ ≤ B := by
  let F := fun i x => hg.tensorNorm (V i x)
  have hc (n) := hg.spatialVolume_measurable b₀ (c.regular n).continuous.measurable
  have hf (i) : Measurable (α := hg.spatialSpace b₀) (F i) :=
    hg.spatialVolume_measurable b₀ (continuousOn_univ.mp (hg.tensorNorm_regularOn (hV i))).measurable
  have hd (i) : Continuous (G i) :=
    continuousOn_univ.mp (hg.tensorNorm_regularOn
      (Tensor.smooth_covariantDerivative hg.toSmoothMetric isOpen_univ (hV i)))
  have hG (n i) : eLpNorm (c.χ n * G i) 2 μ < ⊤ :=
    (compact_memLp hg b₀ 2 ((c.regular n).continuous.mul (hd i))
      ((c.compact n).mul_right (f' := G i))).2
  have hr := h.scale.1
  have hS := zero_le_one.trans h.sobolev
  refine finite_cutoff («μ» := μ) (F := F) («G» := G) (P := S * Real.sqrt N) (Q := 1 + r⁻¹)
    (by positivity) (by positivity) hZ hc c.bounds c.limit hf (fun _ _ => Real.sqrt_nonneg _)
    (fun i => hg.spatialVolume_measurable b₀ (hd i).measurable) hG hz ?_ ha
  filter_upwards [c.tendsto_ε.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro i
  have ht := h.tensor_cutoff_six (hV i) (c.regular n) (c.bounds n)
    (fun x => (c.differential_le n x).trans hn.le)
  rw [ENNReal.ofReal_mul hS,ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one]
  rw [IsRiemannian.tensorLp,hg.scalarLp_univ] at ht
  exact ht

end Family

section Single

variable {d : ℕ} {V : Tensor.Field X M 0 d}
local notation "D" => Tensor.covariantDerivative Initial.basis hg.toSmoothMetric V
local notation "G" => (fun x => hg.tensorNorm (D x))
local notation "z" => (fun x => hg.tensorNorm (V x))

include h

theorem single_cutoff (hV : Tensor.RegularOn Initial.basis ∞ V univ)
    {Z C : ℝ} (hZ : 0 ≤ Z) (hz : hg.tensorLp b₀ 2 univ V ≤ ENNReal.ofReal Z)
    (ha : ∀ᶠ n in atTop, (eLpNorm (c.χ n * G) 2 μ).toReal ^ 2 ≤ C *
      (1 + (eLpNorm (c.χ n * z) 4 μ).toReal ^ 2 + (eLpNorm (c.χ n * G) 2 μ).toReal)) :
    let B := ENNReal.ofReal (listBound 1 (S * Real.sqrt N) (1 + r⁻¹) Z C)
    hg.tensorLp b₀ 2 univ D ≤ B ∧ hg.tensorLp b₀ 6 univ V ≤ B ∧ hg.tensorLp b₀ 4 univ V ≤ B := by
  rw [IsRiemannian.tensorLp,hg.scalarLp_univ] at hz
  have ht := tensor_cutoff h c (d := fun _ : Unit => d) (fun _ => V) (fun _ => hV) hZ
    (C := C) (by simpa using hz) (by simpa only [cutoffSum,Fintype.sum_unique] using! ha)
  simpa [IsRiemannian.tensorLp,hg.scalarLp_univ] using ht

theorem six_of_four (hV : Tensor.RegularOn Initial.basis ∞ V univ)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (h₂ : hg.tensorLp b₀ 2 univ D ≤ ENNReal.ofReal A)
    (h₄ : hg.tensorLp b₀ 4 univ V ≤ ENNReal.ofReal K) :
    hg.tensorLp b₀ 6 univ V ≤ ENNReal.ofReal (S * Real.sqrt N * (A + r ^ (-(1/4:ℝ)) * K)) := by
  have hr := h.scale.1
  have hS := zero_le_one.trans h.sobolev
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ S * Real.sqrt N), ENNReal.ofReal_mul hS,
    ENNReal.ofReal_add hA (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact (h.tensor_six hV).2.trans (mul_le_mul_right (add_le_add h₂ (mul_le_mul_right h₄ _)) _)

/-- Apply to the second form using the given bound on its squared
fourth norm, including the case B = 0. -/
theorem initial_six (hV : Tensor.RegularOn Initial.basis ∞ V univ)
    {B : ℝ} (hB : 0 ≤ B)
    (h₂ : hg.tensorLp b₀ 2 univ D ≤ ENNReal.ofReal B)
    (h₄ : hg.tensorLp b₀ 4 univ V ^ 2 ≤ ENNReal.ofReal B) :
    hg.tensorLp b₀ 6 univ V ≤
      ENNReal.ofReal (S * Real.sqrt N * (B + r ^ (-(1/4:ℝ)) * (1+B))) := by
  refine six_of_four h hV hB (by positivity : 0 ≤ 1+B) h₂ ?_
  rcases le_total (hg.tensorLp b₀ 4 univ V) 1 with h₁|h₁
  · exact h₁.trans (by simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ 1 + B by linarith))
  · have hh := pow_le_pow_right₀ h₁ (by decide : 1 ≤ (2:ℕ))
    rw [pow_one] at hh
    exact hh.trans (h₄.trans (ENNReal.ofReal_le_ofReal (by linarith)))

end Single
end Curvature.DivCurl.Recovery
