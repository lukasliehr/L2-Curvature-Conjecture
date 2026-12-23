import Curvature.Optical.Section.Background.Integration
import Curvature.Sequence.Holder
import Curvature.TransportCap.AbsoluteTransport

/-!
# Transport from the full screen square, part (ii)

Theorem `st:a17-transport-cap:decomposition`(ii). The caps `U` and `V` are the caps of the real
symbols `F₁` and `-d_ν F₂ + F₃`, which do not depend on the frame. The second ray hypothesis pays
for `d_ν [F₂]`, the own sixth norm of `χ` for `‖U‖₆`, and `|χ_ν| U` is bounded by interpolation of
`U` in the third norm and the sixth norm of `Y_ν`.
-/

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ)
open Optical.AngularGeometry Optical.PhaseSlab

section Norms

variable {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W] {μ : Measure X} {f : X → W}

/-- Interpolation of the third norm halfway between the second and the sixth. -/
theorem third_norm (hf : AEMeasurable (fun x => ‖f x‖) μ) :
    eLpNorm f 3 μ ≤ eLpNorm f 2 μ ^ (1 / 2 : ℝ) * eLpNorm f 6 μ ^ (1 / 2 : ℝ) := by
  have h (q : ℝ≥0∞) : eLpNorm (hf.mk _) q μ = eLpNorm f q μ :=
    (eLpNorm_congr_ae hf.ae_eq_mk.symm).trans (eLpNorm_norm f)
  have he : ENNReal.ofReal (1 - 1 / 2) / 2 + ENNReal.ofReal (1 / 2) / 6 = (3:ℝ≥0∞)⁻¹ := by
    have h1 : ENNReal.ofReal (1 - 1 / 2) / 2 ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (by simp)
    have h2 : ENNReal.ofReal (1 / 2) / 6 ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (by simp)
    refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h1,h2⟩) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add h1 h2,ENNReal.toReal_div,ENNReal.toReal_div,
      ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have h1 := Sequence.interpolation (μ := μ) (f := hf.mk _) hf.measurable_mk.norm (θ := 1 / 2)
    ⟨by norm_num,by norm_num⟩ he
  rwa [h,h,h,show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1

/-- The product of a sixth and a third norm. -/
theorem holder_six {a : X → ℝ} (ha : AEMeasurable a μ) (hf : AEMeasurable (fun x => ‖f x‖) μ) :
    eLpNorm (fun x => a x * ‖f x‖) 2 μ ≤ eLpNorm a 6 μ * eLpNorm f 3 μ := by
  have he : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ := by
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  exact (Optical.Section.Background.holder_mul ha.aestronglyMeasurable hf.aestronglyMeasurable
    he).trans_eq (by rw [eLpNorm_norm])

/-- The interpolated bound for a product `x (x l^{5/6})`. -/
theorem half_powers {x l : ℝ} (hx : 0 ≤ x) (hl : 0 < l) :
    ENNReal.ofReal x ^ (1 / 2 : ℝ) * ENNReal.ofReal (x * l ^ (5 / 6 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (x * l ^ (5 / 12 : ℝ)) := by
  have hl' : 0 ≤ l ^ (5 / 6 : ℝ) := Real.rpow_nonneg hl.le _
  have h1 : (x * x) ^ (1 / 2 : ℝ) = x := by rw [← Real.sqrt_eq_rpow,Real.sqrt_mul_self hx]
  rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hx hl') (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hx _),Real.mul_rpow hx hl',← mul_assoc,
    ← Real.mul_rpow hx hx,h1,← Real.rpow_mul hl.le]
  norm_num

end Norms

namespace Cap

variable {S K Ksh : ℝ} {G : Transport S K} {c : Cap G} {m : Localizer Ksh} {a : ℤ} {k : ℕ}
    {P μ : ℝ × Space → Sphere → ℝ} {B κ C : ℝ} {X Y : ℝ × Space → Sphere → Tensor Space 0 2}

private theorem real_enorm (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ :=
  (ofReal_norm _).symm.trans ((congrArg ENNReal.ofReal (Complex.norm_real x)).trans (ofReal_norm x))

/-- The sixth norm of the cap of the first term. -/
theorem Weighted.sixth_norm (w : c.Weighted m B κ P μ) (h : c.Split m.ε Ksh X Y) (hB : 1 ≤ B)
    (hκ : 0 ≤ κ) (hC : 1 ≤ C) (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) (e : SliceFrame G.slab) :
    eLpNorm (c.signed e a k (c.first m P)) 6 G.V ≤ ENNReal.ofReal
      (4 * B ^ 2 * C * (64 * Ksh) * (m.ε * κ) * c.base k * c.Λ ^ (5 / 6 : ℝ)) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hs : 0 ≤ Ksh := zero_le_one.trans m.one_le
  have hb := c.base_nonneg k
  have hl : 0 ≤ c.Λ ^ (5 / 6 : ℝ) := Real.rpow_nonneg c.Λ_pos.le _
  have hD : 0 ≤ 4 * B ^ 2 * C * κ := by positivity
  have h1 : eLpNorm (c.signed e a k (c.first m P)) 6 G.V ≤
      eLpNorm (c.absolute a k (c.first m P)) 6 G.V :=
    eLpNorm_mono_enorm_ae (G.ae_slab.mono fun p hp =>
      (c.signed_le e hp).trans_eq (enorm_eq_self _).symm)
  have h2 := c.norm_mono (a := a) (k := k) (q := 6) (F := c.first m P)
    (F' := fun p θ => G.size p (G.chi p θ)) fun p hp θ hθ => (w.values hB hκ hC hp hθ).2.2.2
  have h3 := c.own_bound c.symbol_size ha k (q := 6) (by norm_num) ENNReal.ofNat_ne_top
  rw [ENNReal.toReal_ofNat,show (1:ℝ) - 1 / 6 = 5 / 6 by norm_num] at h3
  refine h1.trans (h2.trans ((mul_le_mul_right (h3.trans (mul_le_mul_right h.own_chi _))
    _).trans_eq ?_))
  have hb' : 0 ≤ 64 * ((K * c.c) ^ k * c.Λ ^ (5 / 6 : ℝ) * c.γ) := by
    rw [show 64 * ((K * c.c) ^ k * c.Λ ^ (5 / 6 : ℝ) * c.γ) =
      64 * (c.base k * c.Λ ^ (5 / 6 : ℝ)) by rw [base]; ring]
    positivity
  rw [← ENNReal.ofReal_mul hb',← ENNReal.ofReal_mul hD,base]
  congr 1
  ring

/-- The second norm of `d_ν [F₂]`, by the ray norm of the cap of `χ₀ τ`. -/
theorem Weighted.cross_norm (w : c.Weighted m B κ P μ) (hF : c.FirstOrder m.ε) (hB : 1 ≤ B)
    (hκ : 0 ≤ κ) (e : SliceFrame G.slab) :
    eLpNorm (fun p => ((-G.d p c.ν : ℝ) : ℂ) • c.signed e a k (c.second m μ) p) 2 G.V ≤
      ENNReal.ofReal (2 * K ^ 2 * B * (m.ε * κ)) *
        c.R (c.signed e a k fun p θ => m.χ₀ p.2 * G.tau p θ) := by
  have hK := G.one_le
  have hε := m.pos.le
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let M (p : ℝ × Space) : ℝ := G.d p c.ν * μ p c.ν
  let Z := c.signed e a k fun p θ => m.χ₀ p.2 * G.tau p θ
  have h1 (p : ℝ × Space) : c.signed e a k (c.second m μ) p = (μ p c.ν : ℂ) • Z p :=
    c.signed_mul fun θ _ => by
      rw [second]
      ring
  have hM : Measurable (c.slab.restrict fun p => ‖M p‖ₑ) :=
    (Measurable.mul (c.symbol_d.at c.center_mem) (w.borel_μ.at c.center_mem)).enorm
  have hs : c.Symbol fun p θ => m.χ₀ p.2 * G.tau p θ := (c.symbol_cut m).mul c.symbol_tau
  have hZ : Measurable (c.slab.restrict fun p => ‖Z p‖ₑ) := (c.signed_borel e hs).enorm
  have h2 : eLpNorm (fun p => ((-G.d p c.ν : ℝ) : ℂ) • c.signed e a k (c.second m μ) p) 2 G.V =
      eLpNorm (fun p => ‖M p‖ₑ * ‖Z p‖ₑ) 2 G.V :=
    eLpNorm_congr_enorm_ae (.of_forall fun p => by
      rw [enorm_eq_self,h1,smul_smul,enorm_smul,← Complex.ofReal_mul,real_enorm,neg_mul,enorm_neg])
  have h3 : c.Q M ≤ ENNReal.ofReal (B * κ * (K * m.ε)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine (c.Q_scale (C := B * κ) (g := fun p => G.d p c.ν) fun p hp => ?_).trans
      (mul_le_mul_right (le_add_self.trans hF.centre) _)
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (w.μ_le p hp c.ν c.center_mem) (abs_nonneg _)
  have h6 : √(2 * K) ≤ 2 * K := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  rw [h2]
  refine ((G.products c.ν (M := M) (Z := Z) hM hZ).2.1).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ((mul_le_mul_right h3 _).trans ?_) _
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq ?_)
  ring

/-- The product with `|χ_ν|`, by the third norm and the sixth norm of `Y_ν`. -/
theorem Split.product_norm (h : c.Split m.ε Ksh X Y) (hF : c.FirstOrder m.ε) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {U : ℝ × Space → W}
    (hU : AEMeasurable (fun p => ‖U p‖) G.V) :
    eLpNorm (fun p => (G.size p (G.chi p c.ν) : ℂ) • U p) 2 G.V ≤
      ENNReal.ofReal (Ksh * m.ε) * eLpNorm U 3 G.V +
        ENNReal.ofReal ((Ksh + K) * m.ε) * eLpNorm U 2 G.V := by
  have hs : c.Symbol fun p θ => G.size p (Y p θ,0) := h.borel_Y.length G.slab
  have hY : AEMeasurable (fun p => G.size p (Y p c.ν,0)) G.V := G.ae_borel (hs.at c.center_mem)
  have h1 : ∀ᵐ p ∂G.V, ‖(G.size p (G.chi p c.ν) : ℂ) • U p‖ ≤
      ‖G.size p (Y p c.ν,0) * ‖U p‖ + (Ksh + K) * m.ε * ‖U p‖‖ := G.ae_slab.mono fun p hp => by
    have h2 := h.size_le hF hp c.center_mem
    have h3 : 0 ≤ G.size p (G.chi p c.ν) := length_nonneg _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg h3,← add_mul]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (le_abs_self _)
  refine (eLpNorm_mono_ae h1).trans ((eLpNorm_add_le (hY.mul hU).aestronglyMeasurable
    (hU.const_mul _).aestronglyMeasurable one_le_two).trans (add_le_add ?_ ?_))
  · exact (holder_six hY hU).trans (mul_le_mul_left h.centre _)
  · refine TransportCap.norm_scale (.of_forall fun p => ?_) 2
    rw [enorm_mul,enorm_norm]
    refine mul_le_mul_left (le_of_eq (Real.enorm_of_nonneg ?_)) _
    have h4 := G.one_le
    have h5 := m.one_le
    exact mul_nonneg (by linarith) m.pos.le

/-- The numerical bounds of the ray inputs by the common factor of (ii). -/
theorem rank_bounds (c : Cap G) {A₀ C₀ : ℝ} (hA₀ : 1 ≤ A₀) (hC₀ : 1 ≤ C₀) (k : ℕ) :
    0 ≤ rank (max K A₀) C₀ c.c k * c.γ ∧
      rank A₀ C₀ c.c k * c.γ ≤ rank (max K A₀) C₀ c.c k * c.γ ∧
        c.base k ≤ rank (max K A₀) C₀ c.c k * c.γ := by
  have hc := c.pos.le
  have hγ := c.γ_nonneg
  have hK : 0 ≤ K := zero_le_one.trans G.one_le
  have h0 : 0 ≤ C₀ := zero_le_one.trans hC₀
  have h1 : 0 ≤ A₀ := zero_le_one.trans hA₀
  have h2 : 0 ≤ max K A₀ := hK.trans (le_max_left _ _)
  have h3 : (1:ℝ) ≤ (1 + k) ^ 4 := one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  have h4 : 0 ≤ (max K A₀ * c.c) ^ k := by positivity
  refine ⟨by unfold rank; positivity,?_,?_⟩
  · unfold rank
    have := le_max_right K A₀
    gcongr
  · refine mul_le_mul_of_nonneg_right ?_ hγ
    calc (K * c.c) ^ k ≤ (max K A₀ * c.c) ^ k := by
          have := le_max_left K A₀
          gcongr
      _ = 1 * (max K A₀ * c.c) ^ k * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hC₀ h4) h3 zero_le_one (by positivity)

end Cap

end Curvature.TransportCap
