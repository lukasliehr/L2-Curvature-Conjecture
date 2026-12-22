import Curvature.Strichartz.Maximal
import Curvature.Strichartz.Potential.Hedberg

/-!
# Fractional integration with the stated Euclidean constant

Steps 1–2 of `sc:strichartz:HLS`. Estimate the extended absolute
potential before taking its finite-valued version. Both measurability
statements concern the original pointwise outputs, including on the
divergence set.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strichartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℂ} {α p : ℝ}

def target (n : ℕ) (α p : ℝ) : ℝ := n * p / (n - α*p)

def hlsCost (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (α p : ℝ) :=
  (nearCost E α + farCost E α p) *
    maximalCost (finrank ℝ E) p ^ (p / target (finrank ℝ E) α p)

local notation "d" => (finrank ℝ E : ℝ)
local notation "q" => target (finrank ℝ E) α p
local notation "θ" => α*p / (finrank ℝ E : ℝ)
local notation "A" => eLpNorm f (ENNReal.ofReal p) volume

theorem exponents {n : ℕ} (ha : 0 < α) (hp : 1 < p) (h : p < n/α) :
    let q₀ := target n α p
    1 < q₀ ∧ q₀ * (1 - α*p/n) = p ∧ p / q₀ = 1 - α*p/n := by
  have hp₀ := zero_lt_one.trans hp
  have h₁ : α*p < (n : ℝ) := (mul_comm α p).trans_lt ((lt_div_iff₀ ha).mp h)
  have hn := (mul_pos ha hp₀).trans h₁
  have hn' := sub_pos.mpr h₁
  have hq : 1 < target n α p :=
    (one_lt_div hn').mpr ((sub_lt_self _ (mul_pos ha hp₀)).trans (lt_mul_of_one_lt_right hn hp))
  have he : p / target n α p = 1 - α*p/n := by
    unfold target
    field_simp
  exact ⟨hq,by rw [← he,mul_div_cancel₀ _ (zero_lt_one.trans hq).ne'],he⟩

theorem hlsCost_pos (ha : 0 < α) (hp : 1 < p) (h : p < d/α) : 0 < hlsCost E α p :=
  mul_pos (add_pos (nearCost_pos E ha) (farCost_pos ha hp h))
    (Real.rpow_pos_of_pos (maximalCost_pos _ hp) _)

omit [Nontrivial E] in
theorem potential_le_real (α : ℝ) (f : E → ℂ) (x : E) :
    ‖potential α f x‖ ≤ (absolute α f x).toReal := by
  by_cases hh : absolute α f x = ⊤
  · rw [divergent α hh,norm_zero,hh,ENNReal.toReal_top]
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono hh (potential_le α f x)

theorem hls_extended (ha : 0 < α) (hd : α < d) (hp : 1 < p) (h : p < d/α)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (absolute α f) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (hlsCost E α p) * A := by
  have hm := maximal_measurable (hf.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp.le))
  have hb := (maximal_Lp hp hf).2.2.2
  obtain ⟨hq,h₁,h₂⟩ := exponents ha hp h
  have hθ := theta_range ha hp h
  have ht := sub_pos.mpr hθ.2
  let c := ENNReal.ofReal (nearCost E α + farCost E α p)
  have hle : eLpNorm (absolute α f) (ENNReal.ofReal q) volume ≤
      c * A ^ θ * eLpNorm (fun x => ‖maximal f x‖ₑ ^ (1-θ)) (ENNReal.ofReal q) volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
      (hm.enorm.pow_const _).aestronglyMeasurable (.of_forall fun x => ?_)
    simp only [enorm_eq_self]
    exact hedberg ha hd hp h hf x
  rw [eLpNorm_enorm_rpow _ ht,← ENNReal.ofReal_mul (zero_lt_one.trans hq).le,h₁] at hle
  refine hle.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow hb ht.le) _).trans_eq ?_)
  have hc := add_pos (nearCost_pos E ha) (farCost_pos ha hp h)
  rw [hlsCost,h₂,ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_rpow_of_nonneg (maximalCost_pos _ hp).le ht.le,
    ENNReal.mul_rpow_of_nonneg _ _ ht.le,mul_mul_mul_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ hθ.1.le ht.le,add_sub_cancel,ENNReal.rpow_one]

structure PotentialBound (α p : ℝ) (f : E → ℂ) : Prop where
  measurable_abs : Measurable (absolute α f)
  measurable : Measurable (potential α f)
  finite : ∀ᵐ x ∂volume, absolute α f x < ⊤
  pointwise : ∀ x, ‖potential α f x‖ ≤ (absolute α f x).toReal
  mem : MemLp (potential α f) (ENNReal.ofReal (target (finrank ℝ E) α p)) volume
  mem_abs : MemLp (fun x => (absolute α f x).toReal) (ENNReal.ofReal (target (finrank ℝ E) α p)) volume
  dominated : eLpNorm (potential α f) (ENNReal.ofReal (target (finrank ℝ E) α p)) volume ≤
    eLpNorm (fun x => (absolute α f x).toReal) (ENNReal.ofReal (target (finrank ℝ E) α p)) volume
  bound : eLpNorm (fun x => (absolute α f x).toReal) (ENNReal.ofReal (target (finrank ℝ E) α p)) volume ≤
    ENNReal.ofReal (hlsCost E α p) * eLpNorm f (ENNReal.ofReal p) volume

theorem hls_bound (ha : 0 < α) (hd : α < d) (hp : 1 < p) (h : p < d/α)
    (hf : MemLp f (ENNReal.ofReal p) volume) : PotentialBound α p f := by
  have hh := hf.1.ae_eq_mk
  have hb := hf.1.stronglyMeasurable_mk.measurable
  have h₁ := absolute_measurable α hb
  have h₂ := potential_measurable α hb
  rw [← absolute_congr α hh] at h₁
  rw [← potential_congr α hh] at h₂
  have hi := hls_extended ha hd hp h hf
  obtain ⟨hae,hm,he⟩ := extended_version h₁ (zero_lt_one.trans (exponents ha hp h).1)
    (hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2))
  have hdom (x : E) : ‖potential α f x‖ ≤ ‖(absolute α f x).toReal‖ :=
    (potential_le_real α f x).trans_eq (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm
  exact ⟨h₁,h₂,hae,potential_le_real α f,hm.mono h₂.aestronglyMeasurable
    (.of_forall hdom),hm,eLpNorm_mono hdom,he.trans_le hi⟩

end Curvature.Strichartz
