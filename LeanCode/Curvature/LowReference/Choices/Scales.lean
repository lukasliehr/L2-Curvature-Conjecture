import Curvature.LowReference.Choices.Optical
import Curvature.LowReference.Prefix.Prefix
import Curvature.LowReference.SignedDatum.Input

/-!
# The choices for the normalized prefix

Definition `st:fd180-5:choices`. `CommonPreparation` consists of items 1, 2 and 3. A positive number
`θ₁₄₇` enters after them. The two ceilings `θ_cap`, `θ₀` of item 5 are chosen next, and then the
multipliers `C₀ ≥ max(16,C_prep)`, `M ≥ 1` and `0 < d_* ≤ d₀` with `e^{2d_*} ≤ 4/3` of item 4. The
numbers `d₀` and `m₀` depend on items 1 to 3 only, and `δ_pre` on the ceilings and on `C₀`. The
structure `PrefixParameters` contains the numbers in this order, `PrefixParameters.Admissible` all
conditions of the definition. Both precede the datum, its sign, the interval and the size `ε`.
-/

open Set
noncomputable section

namespace Curvature.NormalRecord

open Initial.Annulus (Parameters)
open LowReference.Selected (SignedNumbers)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Items 1, 2 and 3 of `st:fd180-5:choices`. -/
structure CommonPreparation (p : Parameters A) where
  cap : CapChoices p
  optical : OpticalNumbers
  input : InputTolerances

/-- The ceilings `θ_cap` and `θ₀` of item 5. -/
structure Ceilings where
  θcap : ℝ
  θ₀ : ℝ

namespace CommonPreparation

variable (W : CommonPreparation p)

/-- The conditions of items 1, 2 and 3. -/
structure Admissible : Prop where
  cap : W.cap.Admissible.{u}
  optical : W.optical.Admissible.{u} W.cap W.input.aq
  input : W.input.Admissible.{u} W.cap W.optical

/-- The low choices of the normal record. -/
abbrev low : Low p := W.cap.low

/-- `C_ray = max(C_br,C_cap)`. -/
def Cray : ℝ := W.optical.Cray W.cap

/-- `d₀` of item 4, the minimum of one and the distortion tolerances `d_opt`, `d_low`, the one of
`st:a20-reference-unit:exterior` and `d_ext`. -/
def d₀ : ℝ :=
  min 1 (min W.optical.dopt (min W.input.dlow (min W.low.exterior.d₀ W.cap.dext)))

/-- `m₀` of item 5, the minimum of one and the two exterior size bounds. -/
def m₀ : ℝ := min 1 (min W.low.exterior.m₀ W.cap.mext)

/-- `min(ε_prep,d_buf,ε₀)`. -/
def capBound : ℝ := min W.cap.input.εprep (min W.cap.buffer.dbuf W.cap.ε₀)

/-- `min(1/64,θ₁₄₇,η_low,a_q,a_f)`. -/
def opticalBound (θ : ℝ) : ℝ :=
  min (1/64) (min θ (min W.input.ηlow (min W.input.aq W.optical.af)))

/-- `δ_pre = min(θ₀,C₀m₀,C₀/(4K₀),θ_cap,1/(16384C_ray))`. -/
def δpre (C : Ceilings) (C₀ : ℝ) : ℝ :=
  min C.θ₀ (min (C₀ * W.m₀) (min (C₀ / (4 * W.low.K₀)) (min C.θcap (1 / (16384 * W.Cray)))))

theorem one_le_Cray : 1 ≤ W.Cray := OpticalNumbers.one_le_Cray

theorem d₀_le : W.d₀ ≤ 1 ∧ W.d₀ ≤ W.optical.dopt ∧ W.d₀ ≤ W.input.dlow ∧
    W.d₀ ≤ W.low.exterior.d₀ ∧ W.d₀ ≤ W.cap.dext := by
  simpa only [d₀,le_min_iff] using le_refl W.d₀

theorem m₀_le : W.m₀ ≤ 1 ∧ W.m₀ ≤ W.low.exterior.m₀ ∧ W.m₀ ≤ W.cap.mext := by
  simpa only [m₀,le_min_iff] using le_refl W.m₀

theorem δpre_le (C : Ceilings) (C₀ : ℝ) : W.δpre C C₀ ≤ C.θ₀ ∧ W.δpre C C₀ ≤ C₀ * W.m₀ ∧
    W.δpre C C₀ ≤ C₀ / (4 * W.low.K₀) ∧ W.δpre C C₀ ≤ C.θcap ∧
      W.δpre C C₀ ≤ 1 / (16384 * W.Cray) := by
  simpa only [δpre,le_min_iff] using le_refl (W.δpre C C₀)

/-- `128C_ray δ_pre ≤ 1/128`. -/
theorem ray_δpre (C : Ceilings) (C₀ : ℝ) : 128 * W.Cray * W.δpre C C₀ ≤ 1/128 := by
  have hR : 0 < W.Cray := one_pos.trans_le W.one_le_Cray
  calc 128 * W.Cray * W.δpre C C₀
      ≤ 128 * W.Cray * (1 / (16384 * W.Cray)) :=
        mul_le_mul_of_nonneg_left (W.δpre_le C C₀).2.2.2.2 (by positivity)
    _ = 1/128 := by field_simp; norm_num

variable {W} {θ : ℝ}

namespace Admissible

variable (h : W.Admissible.{u})
include h

theorem d₀_pos : 0 < W.d₀ :=
  lt_min one_pos (lt_min h.optical.dopt_pos (lt_min h.input.dlow_pos
    (lt_min W.low.exterior.distortion.1 h.cap.dext_mem.1)))

theorem m₀_pos : 0 < W.m₀ :=
  lt_min one_pos (lt_min W.low.exterior.thresholds.1 h.cap.mext_mem.1)

theorem capBound_pos : 0 < W.capBound :=
  lt_min W.cap.input.εprep_pos (lt_min W.cap.buffer.pos h.cap.ε₀_pos)

theorem opticalBound_pos (hθ : 0 < θ) : 0 < W.opticalBound θ :=
  lt_min (by norm_num) (lt_min hθ (lt_min h.input.ηlow_pos (lt_min h.input.aq_pos
    h.optical.af_pos)))

end Admissible

end CommonPreparation

namespace Ceilings

/-- The conditions on the two ceilings of item 5, `0 < θ_cap ≤ min(ε_prep,d_buf,ε₀)` and
`0 < θ₀ ≤ min(1/64,θ₁₄₇,η_low,a_q,a_f)`. -/
structure Admissible (C : Ceilings) (W : CommonPreparation p) (θ₁₄₇ : ℝ) : Prop where
  cap : C.θcap ∈ Ioc 0 W.capBound
  optical : C.θ₀ ∈ Ioc 0 (W.opticalBound θ₁₄₇)

variable {W : CommonPreparation p} {θ : ℝ}

/-- The displayed minima themselves are admissible. -/
theorem standard (h : W.Admissible.{u}) (hθ : 0 < θ) :
    (⟨W.capBound,W.opticalBound θ⟩ : Ceilings).Admissible W θ :=
  ⟨⟨h.capBound_pos,le_rfl⟩,⟨h.opticalBound_pos hθ,le_rfl⟩⟩

namespace Admissible

variable {C : Ceilings} (hC : C.Admissible W θ)
include hC

/-- Taking a further minimum with positive numbers preserves both inequalities. -/
theorem lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (⟨min C.θcap a,min C.θ₀ b⟩ : Ceilings).Admissible W θ :=
  ⟨⟨lt_min hC.cap.1 ha,(min_le_left _ _).trans hC.cap.2⟩,
    ⟨lt_min hC.optical.1 hb,(min_le_left _ _).trans hC.optical.2⟩⟩

theorem cap_le : C.θcap ≤ W.cap.input.εprep ∧ C.θcap ≤ W.cap.buffer.dbuf ∧
    C.θcap ≤ W.cap.ε₀ := by
  simpa only [CommonPreparation.capBound,le_min_iff] using hC.cap.2

theorem optical_le : C.θ₀ ≤ 1/64 ∧ C.θ₀ ≤ θ ∧ C.θ₀ ≤ W.input.ηlow ∧ C.θ₀ ≤ W.input.aq ∧
    C.θ₀ ≤ W.optical.af := by
  simpa only [CommonPreparation.opticalBound,le_min_iff] using hC.optical.2

/-- `θ_cap ≤ ε_prep ≤ η₁` and `θ_cap ≤ ε₀ ≤ min(ε_sel,ε_g)`. -/
theorem cap_range (h : W.Admissible.{u}) : C.θcap ≤ p.η₁ ∧
    C.θcap ≤ min W.low.choices.inverse.ε W.low.choices.threshold :=
  ⟨hC.cap_le.1.trans W.cap.εprep_mem.2,hC.cap_le.2.2.trans h.cap.ε₀_le⟩

/-- The optical tests give `θ₀ ≤ min(η_*/K_W,η_*)` by items 2 and 3, and `θ₀ ≤ min(1,η_opt)`. -/
theorem weight_le (h : W.Admissible.{u}) :
    C.θ₀ ≤ min (W.optical.η / W.optical.K) W.optical.η ∧ C.θ₀ ≤ min 1 W.optical.ηopt := by
  have h₁ := hC.optical_le.2.2.1.trans h.input.ηlow_le
  simp only [le_min_iff] at h₁ ⊢
  exact ⟨h₁.2.2,h₁.1,h₁.2.1⟩

/-- All entries of the minimum `δ_pre` are positive. -/
theorem δpre_pos (h : W.Admissible.{u}) {C₀ : ℝ} (h₀ : 0 < C₀) : 0 < W.δpre C C₀ := by
  have hK : 0 < W.low.K₀ := one_pos.trans_le W.low.one_le_K₀
  have hR : 0 < W.Cray := one_pos.trans_le W.one_le_Cray
  exact lt_min hC.optical.1 (lt_min (mul_pos h₀ h.m₀_pos) (lt_min (by positivity)
    (lt_min hC.cap.1 (by positivity))))

/-- The wave choices of `st:fd180-1:wave-record` with the cap threshold `θ_cap`. -/
def wave (h : W.Admissible.{u}) : WaveChoices W.low where
  K := W.optical.K
  η := W.optical.η
  CH := W.optical.CH
  C₄ := W.optical.C₄
  θ := C.θcap
  one_le := h.optical.one_le_K
  weight_pos := h.optical.weight.1
  weight_le := h.optical.weight.2
  cap_pos := hC.cap.1
  cap_le := (hC.cap_range h).2

end Admissible
end Ceilings

/-- **Definition** `st:fd180-5:choices`, the numbers in their order: the common preparation, the
upper bound `θ₁₄₇`, the two ceilings and the multipliers `C₀`, M, `d_*`. The type of the multipliers
contains `C₀ ≥ max(16,C_prep)`, `M ≥ 1` and `0 < d_* ≤ 1`. -/
structure PrefixParameters (p : Parameters A) where
  common : CommonPreparation p
  θ₁₄₇ : ℝ
  ceilings : Ceilings
  multipliers : Multipliers common.low

namespace PrefixParameters

variable (V : PrefixParameters p)

/-- **Definition** `st:fd180-5:choices`, the conditions. -/
structure Admissible : Prop where
  common : V.common.Admissible.{u}
  θ_pos : 0 < V.θ₁₄₇
  ceilings : V.ceilings.Admissible V.common V.θ₁₄₇
  /-- `d_* ≤ d₀`. -/
  distortion : V.multipliers.d ≤ V.common.d₀
  /-- `e^{2d_*} ≤ 4/3`. -/
  tolerance : Real.exp (2 * V.multipliers.d) ≤ 4/3

/-- The low choices of the normal record. -/
abbrev low : Low p := V.common.low

/-- The number `δ_pre` at the given ceilings and `C₀`. -/
def δpre : ℝ := V.common.δpre V.ceilings V.multipliers.C₀

variable {V}

/-- Every positive ceiling admits `d_*` with `0 < d_* ≤ a` and `e^{2d_*} ≤ 4/3`. -/
theorem exists_distortion {a : ℝ} (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ d ≤ a ∧ Real.exp (2 * d) ≤ 4/3 := by
  have hl : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  refine ⟨min a (Real.log (4/3) / 2),lt_min ha (by positivity),min_le_left _ _,?_⟩
  have h : 2 * min a (Real.log (4/3) / 2) ≤ Real.log (4/3) := by
    linarith [min_le_right a (Real.log (4/3) / 2)]
  exact (Real.exp_le_exp_of_le h).trans (Real.exp_log (by norm_num)).le

/-- The choices of items 4 and 5 are possible in the order of the text: after items 1 to 3 every
`θ₁₄₇ > 0` has admissible ceilings, and after these `C₀ ≥ max(16,C_prep)` and `M ≥ 1` are arbitrary
and `d_*` can be taken below any further positive number. -/
theorem exists_admissible {W : CommonPreparation p} (hW : W.Admissible.{u}) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : Ceilings, C.Admissible W θ ∧ ∀ C₀, max 16 W.low.Cprep ≤ C₀ → ∀ M, 1 ≤ M →
      ∀ a, 0 < a → ∃ μ : Multipliers W.low, μ.C₀ = C₀ ∧ μ.M = M ∧ μ.d ≤ a ∧
        (⟨W,θ,C,μ⟩ : PrefixParameters p).Admissible.{u} := by
  refine ⟨_,Ceilings.standard hW hθ,fun C₀ h₀ M hM a ha => ?_⟩
  obtain ⟨d,hd,hda,hde⟩ := exists_distortion (lt_min ha hW.d₀_pos)
  have hd₀ := hda.trans (min_le_right _ _)
  exact ⟨⟨C₀,M,d,h₀,hM,hd,hd₀.trans W.d₀_le.1⟩,rfl,rfl,hda.trans (min_le_left _ _),
    hW,hθ,Ceilings.standard hW hθ,hd₀,hde⟩

namespace Admissible

variable (h : V.Admissible.{u})
include h

theorem δpre_pos : 0 < V.δpre :=
  h.ceilings.δpre_pos h.common ((by norm_num : (0:ℝ) < 16).trans_le V.multipliers.sixteen_le)

/-- The low parameters of `st:fd180-2:prefix` at the number `C₀`. -/
def prefixChoices : PrefixChoices p :=
  ⟨V.low,h.ceilings.wave h.common,V.multipliers.C₀,V.multipliers.lower⟩

/-- The multipliers of the prefix are the given ones. -/
theorem prefixChoices_eq : (prefixChoices h).low = V.low ∧ (prefixChoices h).C₀ = V.multipliers.C₀ ∧
    (prefixChoices h).multipliers V.multipliers.one_le_M V.multipliers.range = V.multipliers :=
  ⟨rfl,rfl,rfl⟩

/-- The numbers of `st:fd180-6:datum` with the same `d_buf`, `C_buf`, `C_prep`, `C₀`, M, `d_*` and
an arbitrary `η₀ ∈ (0,1]`. -/
def signedNumbers {η₀ : ℝ} (hη : η₀ ∈ Ioc (0:ℝ) 1) : SignedNumbers :=
  ⟨V.common.cap.buffer,V.low.Cprep,V.multipliers.C₀,V.multipliers.M,V.multipliers.d,η₀,
    h.common.cap.prep,V.multipliers.lower,V.multipliers.one_le_M,V.multipliers.range.1,hη⟩

/-- The numbers of `st:fd180-6:datum` are the ones of the definition. -/
theorem signedNumbers_eq {η₀ : ℝ} (hη : η₀ ∈ Ioc (0:ℝ) 1) :
    (h.signedNumbers hη).buffer = V.common.cap.buffer ∧
    (h.signedNumbers hη).Cprep = V.low.Cprep ∧ (h.signedNumbers hη).C₀ = V.multipliers.C₀ ∧
    (h.signedNumbers hη).M = V.multipliers.M ∧ (h.signedNumbers hη).d = V.multipliers.d ∧
    (h.signedNumbers hη).η₀ = η₀ := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The sizes `m = Mε`, `η = C₀Mε`, `β = M²ε` with `max(η,β) ≤ δ_pre` pass all size tests of the
definition: `m ≤ m₀`, `K₀m ≤ 1/4`, `η,β ≤ θ₀ ≤ min(1/64,θ₁₄₇,η_low,a_q,a_f)`, `max(K_W m,β) ≤ η_*`,
`η ≤ θ_cap` and `128C_ray η ≤ 1/128`. -/
theorem tests {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1) {q : Strategy.Selected.Numbers}
    (hq : q = V.multipliers.numbers hε) (hδ : max q.η q.β ≤ V.δpre) :
    q.m ≤ V.common.m₀ ∧ V.low.K₀ * q.m ≤ 1/4 ∧ max q.η q.β ≤ V.ceilings.θ₀ ∧
      max (V.common.optical.K * q.m) q.β ≤ V.common.optical.η ∧ q.η ≤ V.ceilings.θcap ∧
        128 * V.common.Cray * q.η ≤ 1/128 := by
  subst hq
  set q := V.multipliers.numbers hε
  have h₀ : 0 < V.multipliers.C₀ :=
    (by norm_num : (0:ℝ) < 16).trans_le V.multipliers.sixteen_le
  have e : q.η = V.multipliers.C₀ * q.m := rfl
  obtain ⟨d₁,d₂,d₃,d₄,-⟩ := V.common.δpre_le V.ceilings V.multipliers.C₀
  have hη : q.η ≤ V.δpre := (le_max_left _ _).trans hδ
  have hK : 0 < V.low.K₀ := one_pos.trans_le V.low.one_le_K₀
  have hW : 0 < V.common.optical.K := one_pos.trans_le h.common.optical.one_le_K
  have hR : 0 < V.common.Cray := one_pos.trans_le V.common.one_le_Cray
  have hw := (h.ceilings.weight_le h.common).1
  refine ⟨le_of_mul_le_mul_left (e.symm.trans_le (hη.trans d₂)) h₀,?_,hδ.trans d₁,
    max_le ?_ ?_,hη.trans d₄,?_⟩
  · have h₁ := e.symm.trans_le (hη.trans d₃)
    rw [le_div_iff₀ (by positivity)] at h₁
    have h₂ : V.multipliers.C₀ * (4 * (V.low.K₀ * q.m)) ≤ V.multipliers.C₀ * 1 := by linarith
    linarith [le_of_mul_le_mul_left h₂ h₀]
  · have h₁ : q.m ≤ V.common.optical.η / V.common.optical.K :=
      (q.m_le_η.trans (hη.trans d₁)).trans (hw.trans (min_le_left _ _))
    rw [mul_comm]
    exact (le_div_iff₀ hW).mp h₁
  · exact ((le_max_right _ _).trans (hδ.trans d₁)).trans (hw.trans (min_le_right _ _))
  · exact (mul_le_mul_of_nonneg_left hη (by positivity)).trans (V.common.ray_δpre _ _)

/-- A normal record over these choices with `max(η,β) ≤ δ_pre` lies in the domain of the uniform
implication of item 2, so it has the conclusions of that item. Here
`ε_in ≤ 2d_b ≤ ε ≤ m ≤ η ≤ θ_cap ≤ ε₀`. -/
theorem optical_conclusions {ε : ℝ} (N : Record.{u} V.multipliers ε)
    (hδ : max N.q.η N.q.β ≤ V.δpre) : OpticalConclusions V.common.optical N := by
  obtain ⟨-,-,h₀,-,hc,-⟩ := h.tests N.scale rfl hδ
  have ho := h.ceilings.optical_le
  have hs : N.capSize ≤ N.q.η := (N.sizes.2.1.trans N.sizes.2.2.1).trans
    (N.q.ε_le_m.trans N.q.m_le_η)
  exact h.common.optical.uniform N (h.distortion.trans V.common.d₀_le.2.1)
    (h₀.trans ((h.ceilings.weight_le h.common).2.trans (min_le_right _ _)))
    (((le_max_left _ _).trans h₀).trans ho.2.2.2.1) (hs.trans (hc.trans h.ceilings.cap_le.2.2))

end Admissible
end PrefixParameters
end Curvature.NormalRecord
