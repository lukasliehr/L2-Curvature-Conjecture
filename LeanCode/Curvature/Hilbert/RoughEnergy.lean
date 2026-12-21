import Curvature.Hilbert.RoughEnergy.Pointwise
import Curvature.Hilbert.RoughEnergy.Integral
import Curvature.Hilbert.EndCutoffs
import Curvature.Calculus.LapseEnergy.Tests

/-!
# Global derivative from a square-integrable rough Laplacian

For `st:fd006-1:rough-energy`, test the divergence identity by
the squared cutoff. Borel volume suffices throughout, including
the limit of the weighted energies. Only the controlled ends (C1)
are used, with no restriction on the number of ends or tensor rank.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Harmonic (X volumeMeasure laplacian)
open Tensor Tensor.WeightedContractions
open DivCurl (Frame frame_nonempty)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {x : M}
    {d : ℕ} {T : Field X M 0 d}

open Sequence.InitialHierarchy (current current_smooth)
open EndProfile (standard standard_profile speed)

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

local notation "dT" => covariantDerivative b₀ hg.toSmoothMetric T
local notation "μ" => volumeMeasure hg

namespace RoughEnergy

private theorem parts {θ : M → ℝ} (hθ : ContMDiff I ℝ₀ ∞ θ) (hk : HasCompactSupport θ)
    {Z : TangentField X M} (hZ : SmoothOn Z univ) :
    let D := fun p => θ p * θ p * hg.divergence Z p
    let J := fun p => mvfderiv I (θ*θ) p (Z p)
    Integrable D μ ∧ Integrable J μ ∧ (∫ p, D p ∂μ) = -∫ p, J p ∂μ := by
  have hz : ContMDiff I (I).tangent 1 (T% Z) :=
    (contMDiffOn_univ.mp hZ).of_le (by simp)
  have hs : IsCompact (tsupport (θ * θ) ∩ vectorSupport Z) :=
    (hk.mul_right (f' := θ)).inter_right isClosed_closure
  exact hg.global_parts (EuclideanSpace.basisFun (Fin 3) ℝ) hz
    ((hθ.mul hθ).of_le (by simp)) hs

private theorem cutoff_mem {θ f : M → ℝ} (hθ : Continuous θ) (hk : HasCompactSupport θ)
    (hf : Continuous f) :
    let u := fun p => θ p * θ p * f p ^ 2
    Measurable u ∧ Integrable u μ := by
  letI : IsLocallyFiniteMeasure μ :=
    (hg.volumeMeasure_properties (EuclideanSpace.basisFun (Fin 3) ℝ)).1
  let w := fun p => θ p * θ p * f p ^ 2
  have hu : Continuous w := (hθ.mul hθ).mul (hf.pow 2)
  have hc : HasCompactSupport w := by
    refine HasCompactSupport.intro (K := tsupport θ) hk ?_
    intro x hx
    have hz : θ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [w,hz]
  exact ⟨hu.measurable,hu.integrable_of_hasCompactSupport hc⟩

set_option maxHeartbeats 400000 in
theorem localized_integral (hT : RegularOn b₀ ∞ T univ)
    (h₀ : hg.tensorL2 T < ⊤) (hL : hg.tensorL2 (rough hg T) < ⊤)
    {θ : M → ℝ} {a : ℝ} (hθ : ContMDiff I ℝ₀ ∞ θ) (hk : HasCompactSupport θ)
    (ht : ∀ p, θ p ∈ Icc (0:ℝ) 1) (ha : ∀ p, hg.differentialNorm θ p ≤ a) :
    let u := fun p => θ p * θ p * hg.tensorNorm (dT p) ^ 2
    Measurable u ∧ Integrable u μ ∧
      (∫ p, u p ∂μ) ≤ 2 * (hg.tensorL2 (rough hg T)).toReal * (hg.tensorL2 T).toReal +
        4*a^2 * (hg.tensorL2 T).toReal ^ 2 := by
  have hf : MemLp (fun p => hg.tensorNorm (T p)) 2 μ :=
    ⟨(hg.continuous_tensorNorm_regular hT.coarea).aestronglyMeasurable,h₀⟩
  have hv : MemLp (fun p => hg.tensorNorm (rough hg T p)) 2 μ :=
    ⟨(hg.continuous_tensorNorm_regular (rough_regular hg hT).coarea).aestronglyMeasurable,hL⟩
  have hb := hg.continuous_tensorNorm_regular
    (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hT).coarea
  obtain ⟨hu,hi⟩ := cutoff_mem hg hθ.continuous hk hb
  obtain ⟨hd,hj,he⟩ := parts hg hθ hk (current_smooth hg hT)
  refine ⟨hu,hi,?_⟩
  exact test (a := a) («μ» := μ) (D := fun p => θ p * θ p * hg.divergence (current hg T) p)
    (J := fun p => mvfderiv I (θ*θ) p (current hg T p)) hv hf hi hd hj he
    (localized hg hT hθ ht ha)

end RoughEnergy

namespace ControlledEnds

variable {hg} {n : ℕ} {R₀ Λ : ℝ} (A : ControlledEnds hg n R₀ Λ)

include A

theorem rough_energy_integral (hT : RegularOn b₀ ∞ T univ)
    (h₀ : hg.tensorL2 T < ⊤) (hL : hg.tensorL2 (rough hg T) < ⊤) :
    (∫⁻ p, ENNReal.ofReal (hg.tensorNorm (dT p) ^ 2) ∂μ) ≤
      ENNReal.ofReal (2 * (hg.tensorL2 (rough hg T)).toReal * (hg.tensorL2 T).toReal) := by
  let R (j : ℕ) := 2*R₀ + j
  let θ (j : ℕ) := A.cutoff standard (R j)
  let a (j : ℕ) := √Λ * speed standard / R j
  let C := 2 * (hg.tensorL2 (rough hg T)).toReal * (hg.tensorL2 T).toReal
  let B (j : ℕ) := C + 4*(a j)^2 * (hg.tensorL2 T).toReal ^ 2
  let u (j : ℕ) (p : M) := θ j p * θ j p * hg.tensorNorm (dT p) ^ 2
  have hr (j) : 2*R₀ ≤ R j := le_add_of_nonneg_right (by positivity)
  have h (j) : Measurable (u j) ∧ Integrable (u j) μ ∧ (∫ p, u j p ∂μ) ≤ B j := by
    refine RoughEnergy.localized_integral hg hT h₀ hL (A.cutoff_smooth standard_profile (hr j))
      (A.cutoff_compact standard_profile (hr j)) (A.cutoff_range standard_profile (R j)) ?_
    intro p
    rw [← Green.LapseEnergy.energy_length]
    exact A.cutoff_covector standard_profile (hr j) p
  have ht : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_left (by linarith [A.radius]))
      tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop (𝓝 0) := ht.const_div_atTop _
  have hb : Tendsto B atTop (𝓝 C) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero] using
      (((ha.pow 2).const_mul 4).mul_const ((hg.tensorL2 T).toReal ^ 2)).const_add C
  refine RoughEnergy.fatou (u := u) (fun j => (h j).1) (fun j => (h j).2.1)
    (fun j p => mul_nonneg (mul_self_nonneg _) (sq_nonneg _)) (fun j => (h j).2.2) hb ?_
  intro p
  filter_upwards [ht.eventually (A.cutoff_eventually standard_profile p)] with j hj
  change θ j p = 1 at hj
  simp only [u,hj,one_mul]

theorem rough_energy (hT : RegularOn b₀ ∞ T univ)
    (h₀ : hg.tensorL2 T < ⊤) (hL : hg.tensorL2 (rough hg T) < ⊤) :
    hg.tensorL2 dT < ⊤ ∧ (hg.tensorL2 dT).toReal ^ 2 ≤
      2 * (hg.tensorL2 (rough hg T)).toReal * (hg.tensorL2 T).toReal := by
  have hh := A.rough_energy_integral hT h₀ hL
  rw [hg.tensorL2_formula]
  refine ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hh.trans_lt ENNReal.ofReal_lt_top).ne,?_⟩
  rw [← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow,Real.sq_sqrt ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hh

theorem rough_energy_le (hT : RegularOn b₀ ∞ T univ) {B L : ℝ}
    (h₀ : hg.tensorL2 T ≤ ENNReal.ofReal B)
    (hL : hg.tensorL2 (rough hg T) ≤ ENNReal.ofReal L) :
    hg.tensorL2 dT ≤ ENNReal.ofReal √(2 * L * B) := by
  obtain ⟨hf,hh⟩ := A.rough_energy hT (h₀.trans_lt ENNReal.ofReal_lt_top)
    (hL.trans_lt ENNReal.ofReal_lt_top)
  rw [← ENNReal.ofReal_toReal hf.ne]
  apply ENNReal.ofReal_le_ofReal
  by_cases hn : 0 ≤ B ∧ 0 ≤ L
  · exact Real.le_sqrt_of_sq_le (hh.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hn.2 hL) (by norm_num))
      (ENNReal.toReal_le_of_le_ofReal hn.1 h₀) ENNReal.toReal_nonneg
      (mul_nonneg (by norm_num) hn.2)))
  · suffices (hg.tensorL2 dT).toReal = 0 by rw [this]; exact Real.sqrt_nonneg _
    rcases not_and_or.mp hn with hb|hl
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hb),nonpos_iff_eq_zero] at h₀
      rw [h₀,ENNReal.toReal_zero,mul_zero] at hh
      exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hl),nonpos_iff_eq_zero] at hL
      rw [hL,ENNReal.toReal_zero,mul_zero,zero_mul] at hh
      exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))

end ControlledEnds
end Curvature.Hilbert
