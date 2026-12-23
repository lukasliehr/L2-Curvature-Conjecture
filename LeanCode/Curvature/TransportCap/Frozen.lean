import Curvature.TransportCap.Terms

/-!
# The common second norm

Step 2 of Theorem `st:a17-transport-cap:decomposition`. A symbol is compared with its value at the
centre of the cap, which comes out of the cap as a scalar factor. The factor is paid by the ray
norm of the cap of `1`, and the difference is bounded by the two absolute coarea estimates at two,
with `√Λ δ = c_*` and `Λ δ² = c_*²`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab

namespace Transport

variable {S K Ksh : ℝ} (G : Transport S K) (m : Localizer Ksh)

/-- The normal vector in the normal coordinates is a jointly Borel function. -/
theorem normal_borel : Measurable
    ((space (Time.Domain.closedInterval G.pos) Space ×ˢ univ).restrict (Function.uncurry G.N)) := by
  have h0 : OpenPartialHomeomorph.refl Space ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := by
    rw [← chartAt_self_eq (x := (0:Space))]
    exact chart_mem_maximalAtlas _
  have h1 := borel_normal G.phase _ h0
  refine Eq.mp (congrArg Measurable (funext fun z => ?_)) h1
  have h2 : (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (OpenPartialHomeomorph.refl Space) z.val.1.2 :
      Space →L[ℝ] Space) = ContinuousLinearMap.id ℝ Space := mfderiv_id
  exact congrArg (fun L : Space →L[ℝ] Space => L (G.N z.val.1 z.val.2)) h2

/-- The derivative of the cutoff along the generators is jointly Borel. -/
theorem cutSlope_borel : Measurable ((space (Time.Domain.closedInterval G.pos) Space ×ˢ
    univ).restrict (Function.uncurry (G.cutSlope m))) := by
  have h1 : Continuous fun z : Space × Space => fderiv ℝ m.χ₀ z.1 z.2 :=
    ((m.smooth.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  refine Eq.mp (congrArg Measurable (funext fun z => ?_)) (h1.measurable.comp
    ((measurable_subtype_coe.fst.snd).prodMk G.normal_borel))
  exact (cutSlope_eq m z.property.1.1 z.val.2).symm

end Transport

namespace Cap

variable {S K Ksh : ℝ} {G : Transport S K} (c : Cap G) (m : Localizer Ksh) {a : ℤ} {k : ℕ}
    {F F' : ℝ × Space → Sphere → ℝ} {p : ℝ × Space} {ε C D κ : ℝ}

section Symbols

variable {c}

theorem symbol_of (hF : Measurable ((space (Time.Domain.closedInterval G.pos) Space ×ˢ
    univ).restrict (Function.uncurry F))) : c.Symbol F :=
  hF.comp (measurable_inclusion (prod_mono subset_rfl (subset_univ _)))

theorem Symbol.congr (hF : c.Symbol F) (h : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap,
    F p θ = F' p θ) : c.Symbol F' :=
  Eq.mp (congrArg Measurable (funext fun z => h z.val.1 z.property.1.1 z.val.2 z.property.2)) hF

theorem Symbol.at (hF : c.Symbol F) {θ : Sphere} (hθ : θ ∈ c.cap) :
    Measurable (c.slab.restrict fun p => F p θ) :=
  hF.comp (f := fun p : c.slab => (⟨(p.val,θ),p.property,hθ⟩ : ↥(c.slab ×ˢ c.cap)))
    (measurable_subtype_coe.prodMk measurable_const).subtype_mk

/-- A function of the point as a symbol. -/
theorem symbol_const {f : ℝ × Space → ℝ} (hf : Measurable (c.slab.restrict f)) :
    c.Symbol fun p _ => f p :=
  hf.comp (f := fun z : ↥(c.slab ×ˢ c.cap) => (⟨z.val.1,z.property.1⟩ : c.slab))
    measurable_subtype_coe.fst.subtype_mk

/-- The value at the centre is a Borel symbol. -/
theorem Symbol.centre (hF : c.Symbol F) : c.Symbol fun p _ => F p c.ν :=
  symbol_const (hF.at c.center_mem)

theorem symbol_joint (hF : G.phase.JointFunction F) : c.Symbol F := symbol_of (joint_borel hF)

variable (c)

theorem symbol_cut : c.Symbol fun p _ => m.χ₀ p.2 :=
  symbol_const (m.smooth.continuous.measurable.comp measurable_snd |>.comp measurable_subtype_coe)

theorem symbol_size : c.Symbol fun p θ => G.size p (G.chi p θ) :=
  symbol_of ((borel_chi G.phase).length G.slab)

theorem symbol_jump : c.Symbol c.jump := by
  have h := (borel_chi G.phase).mono (subset_univ c.cap)
  exact (h.sub (h.change (j := fun _ => c.ν) measurable_const
    fun _ _ => c.center_mem)).length G.slab

theorem symbol_slope : c.Symbol (G.cutSlope m) := symbol_of (G.cutSlope_borel m)

theorem symbol_tau : c.Symbol G.tau := symbol_joint (joint_tau G.phase)

theorem symbol_d : c.Symbol G.d := symbol_joint (joint_d G.phase)

theorem symbol_b : c.Symbol G.b := symbol_joint joint_b

theorem symbol_weightP (v : ℝ) (r : ℕ) : c.Symbol (G.weightP v r) :=
  (Measurable.pow_const c.symbol_b v).mul ((Measurable.sub_const c.symbol_b 1).pow_const r)

theorem symbol_weightM (ϵ v : ℝ) (r : ℕ) : c.Symbol (G.weightM ϵ v r) :=
  ((c.symbol_weightP v r).add ((Measurable.pow_const c.symbol_b (v + 1)).mul
    (((Measurable.sub_const c.symbol_b 1).pow_const (r - 1)).const_mul (r:ℝ)))).add
      ((c.symbol_weightP v r).const_mul (ϵ * v))

end Symbols

/-- The majorant for the increments of the terms on the cap. -/
def major (ε C : ℝ) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  majorant C ε c.δ (G.d p θ) (G.d p c.ν) (G.size p (G.chi p θ)) (c.jump p θ)

theorem symbol_major (ε C : ℝ) : c.Symbol (c.major ε C) :=
  (((Measurable.add c.symbol_jump (((Measurable.sub c.symbol_d c.symbol_d.centre).const_mul
    ε).norm)).add ((Measurable.const_mul c.symbol_size c.δ).norm)).add
      ((Measurable.const_mul c.symbol_d c.δ).norm)).add
        ((excess_measurable C ε).comp c.symbol_jump)

section Norm

/-- The norm of an absolute cap is subadditive in the symbol. -/
theorem norm_add {F'' : ℝ × Space → Sphere → ℝ} (hF : c.Symbol F) (hF' : c.Symbol F')
    (h : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, |F'' p θ| ≤ |F p θ| + |F' p θ|) :
    eLpNorm (c.absolute a k F'') 2 G.V ≤
      eLpNorm (c.absolute a k F) 2 G.V + eLpNorm (c.absolute a k F') 2 G.V := by
  refine (eLpNorm_mono_enorm_ae (g := c.absolute a k F + c.absolute a k F')
    (G.ae_slab.mono fun p hp => ?_)).trans (eLpNorm_add_le
      (G.ae_borel (c.absolute_borel hF)).aestronglyMeasurable
      (G.ae_borel (c.absolute_borel hF')).aestronglyMeasurable one_le_two)
  rw [enorm_eq_self,enorm_eq_self]
  exact c.absolute_add hF hp (h p hp)

theorem norm_mono {q : ℝ≥0∞} (h : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap,
    |F p θ| ≤ C * |F' p θ|) :
    eLpNorm (c.absolute a k F) q G.V ≤ ENNReal.ofReal C * eLpNorm (c.absolute a k F') q G.V :=
  TransportCap.norm_scale (G.ae_slab.mono fun p hp => by
    rw [enorm_eq_self,enorm_eq_self]
    exact c.absolute_scale (h p hp)) q

/-- The mass factor `(K c_*)^k γ` of the coarea estimates. -/
def base (k : ℕ) : ℝ := (K * c.c) ^ k * c.γ

theorem base_nonneg (k : ℕ) : 0 ≤ c.base k :=
  mul_nonneg (pow_nonneg (mul_nonneg (zero_le_one.trans G.one_le) c.pos.le) k) c.γ_nonneg

theorem root_mul : √c.Λ * c.δ = c.c := mul_div_cancel₀ _ (Real.sqrt_pos.mpr c.Λ_pos).ne'

/-- The coarea estimate by the own second norm. -/
theorem own_two (hF : c.Symbol F) (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) {N : ℝ} (hN : 0 ≤ N)
    (h : c.own 2 F ≤ ENNReal.ofReal (N * c.δ)) :
    eLpNorm (c.absolute a k F) 2 G.V ≤ ENNReal.ofReal (64 * c.base k * N) := by
  have hb := c.base_nonneg k
  refine (c.own_bound hF ha k le_rfl ENNReal.ofNat_ne_top).trans ((mul_le_mul_right h _).trans ?_)
  rw [ENNReal.toReal_ofNat,show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num,← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_mul' (mul_nonneg hN c.δ_pos.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 64 * ((K * c.c) ^ k * √c.Λ * c.γ) * (N * c.δ) = 64 * c.base k * N * (√c.Λ * c.δ) := by
        rw [base]
        ring
    _ ≤ 64 * c.base k * N * 1 := by
        rw [c.root_mul]
        exact mul_le_mul_of_nonneg_left c.le_one (by positivity)
    _ = _ := mul_one _

/-- The coarea estimate by the second norms at the angles. -/
theorem bulk_two (hF : c.Symbol F) (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ θ ∈ c.cap, eLpNorm (fun p => F p θ) 2 G.V ≤ ENNReal.ofReal (N * c.δ ^ 2)) :
    eLpNorm (c.absolute a k F) 2 G.V ≤ ENNReal.ofReal (64 * c.base k * N) := by
  have hb := c.base_nonneg k
  refine (c.bulk_bound hF ha k one_le_two h).trans ?_
  rw [← ENNReal.ofReal_mul' (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : c.Λ * c.δ ^ 2 = c.c ^ 2 := by
    rw [← c.root_mul,mul_pow,Real.sq_sqrt c.Λ_pos.le]
  calc 64 * ((K * c.c) ^ k * c.Λ * c.γ) * (N * c.δ ^ 2) =
        64 * c.base k * N * (c.Λ * c.δ ^ 2) := by
        rw [base]
        ring
    _ ≤ 64 * c.base k * N * 1 := by
        rw [h1]
        exact mul_le_mul_of_nonneg_left (pow_le_one₀ c.pos.le c.le_one) (by positivity)
    _ = _ := mul_one _

/-- The second norm of the absolute cap of the majorant. -/
theorem major_norm (hF : c.FirstOrder ε) (hT : c.Test ε C) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hC : 0 ≤ C) (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) : eLpNorm (c.absolute a k (c.major ε C)) 2 G.V ≤
      ENNReal.ofReal (64 * c.base k * ((4 * K + C) * ε)) := by
  have hK : 0 ≤ K := zero_le_one.trans G.one_le
  have hδ := c.δ_pos.le
  have hb := c.base_nonneg k
  have n1 : eLpNorm (c.absolute a k c.jump) 2 G.V ≤ ENNReal.ofReal (64 * c.base k * (K * ε)) :=
    c.own_two c.symbol_jump ha k (by positivity) (le_self_add.trans hF.increment)
  have s2 : c.Symbol fun p θ => ε * (G.d p θ - G.d p c.ν) :=
    (Measurable.sub c.symbol_d c.symbol_d.centre).const_mul ε
  have n2 : eLpNorm (c.absolute a k fun p θ => ε * (G.d p θ - G.d p c.ν)) 2 G.V ≤
      ENNReal.ofReal (64 * c.base k * (K * ε)) := by
    refine c.own_two s2 ha k (by positivity) ?_
    refine (c.own_scale (C := 1) (F' := fun p θ => G.d p θ - G.d p c.ν) fun p _ θ _ => ?_).trans ?_
    · rw [abs_mul,abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_right hε' (abs_nonneg _)
    · rw [ENNReal.ofReal_one,one_mul]
      exact le_add_self.trans hF.increment
  have hl {f : ℝ × Space → Sphere → ℝ} (hf : c.own 2 f ≤ ENNReal.ofReal (K * ε)) :
      c.own 2 (fun p θ => c.δ * f p θ) ≤ ENNReal.ofReal (K * ε * c.δ) := by
    refine (c.own_scale (C := c.δ) (F' := f) fun p _ θ _ => ?_).trans ?_
    · rw [abs_mul,abs_of_nonneg hδ]
    · rw [mul_comm (K * ε),ENNReal.ofReal_mul hδ]
      exact mul_le_mul_right hf _
  have s3 : c.Symbol fun p θ => c.δ * G.size p (G.chi p θ) := Measurable.const_mul c.symbol_size c.δ
  have n3 : eLpNorm (c.absolute a k fun p θ => c.δ * G.size p (G.chi p θ)) 2 G.V ≤
      ENNReal.ofReal (64 * c.base k * (K * ε)) :=
    c.own_two s3 ha k (by positivity) (hl hF.own_chi)
  have s4 : c.Symbol fun p θ => c.δ * G.d p θ := Measurable.const_mul c.symbol_d c.δ
  have n4 : eLpNorm (c.absolute a k fun p θ => c.δ * G.d p θ) 2 G.V ≤
      ENNReal.ofReal (64 * c.base k * (K * ε)) :=
    c.own_two s4 ha k (by positivity) (hl hF.own_d)
  have s5 : c.Symbol fun p θ => excess C ε (c.jump p θ) :=
    (excess_measurable C ε).comp c.symbol_jump
  have n5 : eLpNorm (c.absolute a k fun p θ => excess C ε (c.jump p θ)) 2 G.V ≤
      ENNReal.ofReal (64 * c.base k * (C * ε)) := by
    refine c.bulk_two s5 ha k (by positivity) fun θ hθ =>
      (hT θ hθ).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (sq_nonneg _)
    rw [sq]
    exact mul_le_of_le_one_left hε hε'
  -- the partial sums
  let f₂ (p : ℝ × Space) (θ : Sphere) : ℝ := |c.jump p θ| + |ε * (G.d p θ - G.d p c.ν)|
  let f₃ (p : ℝ × Space) (θ : Sphere) : ℝ := f₂ p θ + |c.δ * G.size p (G.chi p θ)|
  let f₄ (p : ℝ × Space) (θ : Sphere) : ℝ := f₃ p θ + |c.δ * G.d p θ|
  have h₂ (p θ) : 0 ≤ f₂ p θ := by positivity
  have h₃ (p θ) : 0 ≤ f₃ p θ := add_nonneg (h₂ p θ) (abs_nonneg _)
  have h₄ (p θ) : 0 ≤ f₄ p θ := add_nonneg (h₃ p θ) (abs_nonneg _)
  have m₂ : c.Symbol f₂ := (Measurable.norm c.symbol_jump).add s2.norm
  have m₃ : c.Symbol f₃ := Measurable.add m₂ s3.norm
  have m₄ : c.Symbol f₄ := Measurable.add m₃ s4.norm
  have e₂ := c.norm_add (a := a) (k := k) (F'' := f₂) c.symbol_jump s2 fun p _ θ _ =>
    (abs_of_nonneg (h₂ p θ)).le
  have e₃ := c.norm_add (a := a) (k := k) (F'' := f₃) m₂ s3 fun p _ θ _ =>
    (abs_of_nonneg (h₃ p θ)).trans_le (add_le_add_left (le_abs_self _) _)
  have e₄ := c.norm_add (a := a) (k := k) (F'' := f₄) m₃ s4 fun p _ θ _ =>
    (abs_of_nonneg (h₄ p θ)).trans_le (add_le_add_left (le_abs_self _) _)
  have e₅ := c.norm_add (a := a) (k := k) (F'' := c.major ε C) m₄ s5 fun p _ θ _ => by
    have h0 : 0 ≤ c.jump p θ := length_nonneg _
    rw [major,abs_of_nonneg (majorant_nonneg h0),abs_of_nonneg (h₄ p θ),
      abs_of_nonneg (excess_nonneg _ _ _)]
    simp only [f₄,f₃,f₂,abs_of_nonneg h0]
    rfl
  refine (e₅.trans (add_le_add (e₄.trans (add_le_add (e₃.trans (add_le_add (e₂.trans
    (add_le_add n1 n2)) n3)) n4)) n5)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Norm

end Cap

end Curvature.TransportCap
