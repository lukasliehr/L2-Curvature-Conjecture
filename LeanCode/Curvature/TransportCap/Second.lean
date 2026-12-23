import Curvature.TransportCap.Frozen

/-!
# Second norms of the caps of the terms

Step 2 of Theorem `st:a17-transport-cap:decomposition` for one symbol `F`. If `F_ν` is bounded by
`D|χ_ν|` and `F - F_ν` by `D` times the majorant, the cap of `F` converges absolutely almost
everywhere and its second norm is at most `C D ε (𝓡_ν([1]) + (K c_*)^k γ)`.
-/

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ)
open Optical.AngularGeometry Optical.PhaseSlab

namespace Cap

variable {S K : ℝ} {G : Transport S K} (c : Cap G) {a : ℤ} {k : ℕ}
    {F : ℝ × Space → Sphere → ℝ} {p : ℝ × Space} {ε C D : ℝ}

theorem symbol_one : c.Symbol fun _ _ => 1 := measurable_const

/-- The absolute cap of `1` is finite almost everywhere. -/
theorem one_finite (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) :
    ∀ᵐ p ∂G.V, c.absolute a k (fun _ _ => 1) p < ⊤ := by
  have h : eLpNorm (c.absolute a k fun _ _ => 1) ⊤ G.V ≤
      ENNReal.ofReal (64 * ((K * c.c) ^ k * c.Λ * c.γ)) * 1 := by
    refine c.bulk_bound c.symbol_one ha k le_top fun θ _ => ?_
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun _ => by rw [enorm_one])
  exact c.converges c.symbol_one ENNReal.top_ne_zero
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.one_ne_top) h)

theorem R_congr {W W' : Type*} [NormedAddCommGroup W] [NormedAddCommGroup W']
    {H : ℝ × Space → W} {H' : ℝ × Space → W'}
    (h : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ‖H p‖ = ‖H' p‖) : c.R H = c.R H' := by
  let x := (G.chart c.ν).point
  change mixed volume (Icc 0 S) 2 ⊤ (fun q => H (x q)) =
    mixed volume (Icc 0 S) 2 ⊤ fun q => H' (x q)
  refine mixed_congr measurableSet_Icc fun t ht z => ?_
  rw [← ofReal_norm,← ofReal_norm]
  exact congrArg ENNReal.ofReal (h (x (t,z)) ht)

/-- The ray norms of the caps do not depend on the frame. -/
theorem ray_frame (e e' : SliceFrame G.slab) :
    c.R (c.signed e a k F) = c.R (c.signed e' a k F) :=
  c.R_congr fun _ hp => c.signed_norm e' e hp

theorem finite_mul {y : ℝ} (hp : c.absolute a k (fun _ _ => 1) p < ⊤) :
    c.absolute a k (fun _ _ => y) p < ⊤ :=
  (c.absolute_scale (C := |y|) (F' := fun _ _ => 1) fun θ _ => by
    rw [abs_one,mul_one]).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp)

/-- Comparison of a cap with the cap of the value at the centre. -/
theorem frozen (hF : c.Symbol F) (ha : a ∈ Icc (-2:ℤ) 1) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hN : eLpNorm (c.absolute a k fun p θ => F p θ - F p c.ν) 2 G.V ≤ A) :
    (∀ᵐ p ∂G.V, c.absolute a k F p < ⊤) ∧ ∀ e : SliceFrame G.slab,
      eLpNorm (c.signed e a k F) 2 G.V ≤ ENNReal.ofReal √(2 * K) *
        (c.Q (fun p => F p c.ν) * c.R (c.signed e a k fun _ _ => 1)) + A := by
  have hd : c.Symbol fun p θ => F p θ - F p c.ν := Measurable.sub hF hF.centre
  have h1 := c.one_finite ha k
  have h2 := c.converges hd two_ne_zero (ne_top_of_le_ne_top hA hN)
  have h3 (p : ℝ × Space) (θ : Sphere) : |F p θ| ≤ |F p c.ν| + |F p θ - F p c.ν| := by
    have := abs_add_le (F p c.ν) (F p θ - F p c.ν)
    rwa [add_sub_cancel] at this
  constructor
  · filter_upwards [h1,h2,G.ae_slab] with p hp hp' hs
    exact (c.absolute_add hF.centre hs fun θ _ => h3 p θ).trans_lt
      (ENNReal.add_lt_top.mpr ⟨c.finite_mul hp,hp'⟩)
  intro e
  let M (p : ℝ × Space) : ℝ := F p c.ν
  let Z := c.signed e a k fun _ _ => 1
  have hM : Measurable (c.slab.restrict fun p => ‖M p‖ₑ) := (hF.at c.center_mem).enorm
  have hZ : Measurable (c.slab.restrict fun p => ‖Z p‖ₑ) := (c.signed_borel e c.symbol_one).enorm
  have hMZ : Measurable (c.slab.restrict fun p => ‖M p‖ₑ * ‖Z p‖ₑ) := hM.mul hZ
  have h4 : ∀ᵐ p ∂G.V, ‖c.signed e a k F p‖ₑ ≤
      ‖‖M p‖ₑ * ‖Z p‖ₑ + c.absolute a k (fun p θ => F p θ - F p c.ν) p‖ₑ := by
    filter_upwards [h1,h2,G.ae_slab] with p hp hp' hs
    have h5 := c.signed_add (e := e) (F'' := F) hF.centre hd hs (c.finite_mul hp) hp'
      fun θ _ => (add_sub_cancel _ _).symm
    have h6 : c.signed e a k (fun p _ => F p c.ν) p = (M p : ℂ) • Z p :=
      c.signed_mul fun θ _ => (mul_one _).symm
    rw [enorm_eq_self,h5,h6]
    refine (enorm_add_le _ _).trans (add_le_add (le_of_eq ?_) (c.signed_le e hs))
    rw [enorm_smul]
    congr 1
    exact (ofReal_norm _).symm.trans ((congrArg ENNReal.ofReal (Complex.norm_real _)).trans
      (ofReal_norm _))
  refine (eLpNorm_mono_enorm_ae h4).trans ((eLpNorm_add_le
    (G.ae_borel hMZ).aestronglyMeasurable
    (G.ae_borel (c.absolute_borel hd)).aestronglyMeasurable one_le_two).trans ?_)
  exact add_le_add (G.products c.ν (M := M) (Z := Z) hM hZ).2.1 hN

/-- The constant for the second norms of the terms. -/
def secondConstant (K C : ℝ) : ℝ := 2 * K ^ 2 + 64 * (4 * K + C)

/-- The second norm of the cap of a term. -/
theorem term_norm (hF : c.FirstOrder ε) (hT : c.Test ε C) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hC : 0 ≤ C) (ha : a ∈ Icc (-2:ℤ) 1) (hs : c.Symbol F) (hD : 0 ≤ D)
    (h1 : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → |F p c.ν| ≤ D * |G.size p (G.chi p c.ν)|)
    (h2 : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap,
      |F p θ - F p c.ν| ≤ D * c.major ε C p θ) :
    (∀ᵐ p ∂G.V, c.absolute a k F p < ⊤) ∧ ∀ e : SliceFrame G.slab,
      eLpNorm (c.signed e a k F) 2 G.V ≤ ENNReal.ofReal (D * secondConstant K C * ε) *
        (c.R (c.signed e a k fun _ _ => 1) + ENNReal.ofReal (c.base k)) := by
  have hK := G.one_le
  have hb := c.base_nonneg k
  have hc : 2 * K ^ 2 ≤ secondConstant K C ∧ 64 * (4 * K + C) ≤ secondConstant K C := by
    unfold secondConstant
    constructor <;> nlinarith [sq_nonneg K]
  have hm : eLpNorm (c.absolute a k fun p θ => F p θ - F p c.ν) 2 G.V ≤
      ENNReal.ofReal (D * (64 * c.base k * ((4 * K + C) * ε))) := by
    rw [ENNReal.ofReal_mul hD]
    refine (c.norm_mono (F' := c.major ε C) fun p hp θ hθ => (h2 p hp θ hθ).trans ?_).trans
      (mul_le_mul_right (c.major_norm hF hT hε hε' hC ha k) _)
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hD
  obtain ⟨h3,h4⟩ := c.frozen hs ha ENNReal.ofReal_ne_top hm
  refine ⟨h3,fun e => (h4 e).trans ?_⟩
  have h5 : c.Q (fun p => F p c.ν) ≤ ENNReal.ofReal (D * (K * ε)) := by
    rw [ENNReal.ofReal_mul hD]
    exact (c.Q_scale h1).trans (mul_le_mul_right (le_self_add.trans hF.centre) _)
  have h6 : √(2 * K) ≤ 2 * K := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    refine mul_le_mul_left ((mul_le_mul_right h5 _).trans ?_) _
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc √(2 * K) * (D * (K * ε)) ≤ 2 * K * (D * (K * ε)) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = D * (2 * K ^ 2) * ε := by ring
      _ ≤ _ := by
          have := hc.1
          gcongr
  · rw [← ENNReal.ofReal_mul' hb]
    refine ENNReal.ofReal_le_ofReal ?_
    calc D * (64 * c.base k * ((4 * K + C) * ε)) = D * (64 * (4 * K + C)) * ε * c.base k := by ring
      _ ≤ _ := by
          have := hc.2
          gcongr

end Cap

end Curvature.TransportCap
