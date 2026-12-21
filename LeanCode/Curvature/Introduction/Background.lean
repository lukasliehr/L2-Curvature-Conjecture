import Curvature.Geometry.CapJets
import Curvature.Geometry.MetricDefinitions.SpatialMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Background for initial data and the two theorem statements

`st:xb-001:open-norm-exterior`, `st:xb-001:fourth-power-size` and
the seven items of `st:zp-s001:background`. For the third linked
lemma, `st:xb-001:smooth-local-composition`, use
`Curvature.smoothLocalComposition` from `Geometry.CapJets`. It composes
the given extensions on an open neighbourhood of the specified point,
without an interior hypothesis on any of the three subtypes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Introduction

/-- The domain of the asymptotically flat end chart. Only the seminorm
topology is needed for this assertion. -/
theorem open_norm_exterior (E : Type*) [SeminormedAddGroup E] :
    IsOpen {x : E | 1 < ‖x‖} :=
  isOpen_lt continuous_const continuous_norm

section Sizes

variable {X : Type*} [MeasurableSpace X]

/-- The natural powers in the integral and the real exponent on the
integral give exactly the extended norm, even for an arbitrary function. -/
theorem natural_size (μ : Measure X) (h : X → ℝ) {p : ℕ} (hp : p ≠ 0) :
    eLpNorm h p μ = (∫⁻ x, ENNReal.ofReal (|h x|^p) ∂μ) ^ (1 / (p:ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hp) (by simp)]
  simp only [ENNReal.toReal_natCast, Real.enorm_eq_ofReal_abs, ENNReal.rpow_natCast,
    ENNReal.ofReal_pow (abs_nonneg _)]

/-- The extended L² size of the square equals the natural square of the
L⁴ size. Neither side is converted to a real number. -/
theorem fourth_power_size (μ : Measure X) (h : X → ℝ) :
    (∫⁻ x, ENNReal.ofReal (|h x ^ 2| ^ 2) ∂μ) ^ (1/2:ℝ) =
      ((∫⁻ x, ENNReal.ofReal (|h x| ^ 4) ∂μ) ^ (1/4:ℝ)) ^ 2 := by
  have he : (∫⁻ x, ENNReal.ofReal (|h x ^ 2| ^ 2) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (|h x| ^ 4) ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [abs_pow, ← pow_mul]
  rw [he, ← ENNReal.rpow_mul_natCast, show (1/4:ℝ) * ↑(2:ℕ) = 1/2 by norm_num]

theorem fourth_power_eLpNorm (μ : Measure X) (h : X → ℝ) :
    eLpNorm (fun x => h x ^ 2) 2 μ = eLpNorm h 4 μ ^ 2 := by
  have h₂ := natural_size μ (fun x => h x ^ 2) (by decide : (2:ℕ) ≠ 0)
  have h₄ := natural_size μ h (by decide : (4:ℕ) ≠ 0)
  norm_num only [Nat.cast_ofNat] at h₂ h₄
  rw [h₂, h₄, fourth_power_size]

theorem fourth_power_spatial (μ : Measure X) (A : Set X) (h : X → ℝ) :
    Spatial.extendedNorm μ 2 A (fun x => h x ^ 2) = Spatial.extendedNorm μ 4 A h ^ 2 :=
  fourth_power_eLpNorm (μ.restrict A) h

end Sizes

namespace Background

/-! ## (1) Compact cores, open sets and measures -/

theorem compact_complement {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (h : IsCompact K) : IsClosed K ∧ IsOpen Kᶜ :=
  ⟨h.isClosed, isOpen_compl_iff.mpr h.isClosed⟩

theorem measurable_open {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {U : Set X} (h : IsOpen U) : MeasurableSet U :=
  h.measurableSet

theorem borel_opens (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] :
    OpensMeasurableSpace X := inferInstance

theorem measure_inclusion {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A B : Set X} (h : A ⊆ B) : μ A ≤ μ B := measure_mono h

/-! ## (2) Real and extended measurable functions -/

theorem ofReal_borel :
    Continuous ENNReal.ofReal ∧ Measurable ENNReal.ofReal ∧
      ∀ a : ℝ, (ENNReal.ofReal a).toReal = max a 0 ∧ ENNReal.ofReal a < ⊤ :=
  ⟨ENNReal.continuous_ofReal, ENNReal.measurable_ofReal,
    fun _ => ⟨ENNReal.toReal_ofReal', ENNReal.ofReal_lt_top⟩⟩

theorem lift_measurable {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun x => ENNReal.ofReal (f x)) := hf.ennreal_ofReal

theorem continuous_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℝ} (hf : Continuous f) :
    Measurable f ∧ Measurable (fun x => ENNReal.ofReal (f x)) :=
  ⟨hf.measurable, lift_measurable hf.measurable⟩

/-! ## (3) Indexed bounds, including an empty index type -/

theorem indexed_bounds {D : Sort*} (f : D → ℝ≥0∞) :
    (∀ i, iInf f ≤ f i) ∧ (∀ i, f i ≤ iSup f) ∧
    (∀ a, (∀ i, a ≤ f i) → a ≤ iInf f) ∧ (∀ b, (∀ i, f i ≤ b) → iSup f ≤ b) :=
  ⟨iInf_le f, le_iSup f, fun _ => le_iInf, fun _ => iSup_le⟩

theorem empty_bounds {D : Sort*} [IsEmpty D] (f : D → ℝ≥0∞) : iInf f = ⊤ ∧ iSup f = 0 :=
  ⟨iInf_of_empty f, iSup_of_empty f⟩

/-! ## (4) Open domains and maps of subtypes -/

theorem open_interval (a b : ℝ) : IsOpen (Ioo a b) := isOpen_Ioo

section Topology
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem continuous_constant (y : Y) : Continuous (fun _ : X => y) := continuous_const

theorem continuous_norm_map (E : Type*) [SeminormedAddGroup E] :
    Continuous (fun e : E => ‖e‖) := continuous_norm

theorem open_preimage {f : X → Y} {V : Set Y} (hf : Continuous f) (hV : IsOpen V) :
    IsOpen (f ⁻¹' V) := hV.preimage hf

theorem open_strict {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    IsOpen {x | u x < v x} := isOpen_lt hu hv

theorem whole_space (X : Type*) [TopologicalSpace X] : IsOpen (univ : Set X) := isOpen_univ

theorem subtype_inclusion (A : Set X) : Continuous (Subtype.val : A → X) :=
  continuous_subtype_val

theorem continuous_restrict_iff (A : Set X) (f : X → Y) :
    ContinuousOn f A ↔ Continuous (A.restrict f) := continuousOn_iff_continuous_restrict

theorem open_overlap {U : Set X} {V : Set Y} {f : X → Y}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContinuousOn f U) : IsOpen (U ∩ f ⁻¹' V) :=
  hf.isOpen_inter_preimage hU hV

theorem continuous_composition {f : X → Y} {g : Y → Z} (hf : Continuous f) (hg : Continuous g) :
    Continuous (g ∘ f) := hg.comp hf

theorem subtype_map {A : Set X} {B : Set Y} {h : A → Y}
    (hh : Continuous h) (hb : ∀ a, h a ∈ B) :
    Continuous (fun a => (⟨h a, hb a⟩ : B)) := hh.subtype_mk hb

theorem restrict_map {A : Set X} {B : Set Y} {f : X → Y} (hf : Continuous f) (h : MapsTo f A B) :
    Continuous (h.restrict f A B) :=
  subtype_map (continuous_composition (subtype_inclusion A) hf) fun a => h a.property

end Topology

/-! ## (5) Nonnegative integrals and powers -/

theorem integral_congr {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u v : X → ℝ≥0∞} (he : ∀ x, u x = v x) :
    (∫⁻ x, u x ∂μ) = ∫⁻ x, v x ∂μ := lintegral_congr he

theorem extended_powers (b : ℝ≥0∞) :
    (∀ n : ℕ, n ≠ 0 → (b ^ (n:ℝ)⁻¹)^n = b) ∧ (b^(1/2:ℝ))^2 = b ∧
    ∀ q : ℝ, ∀ n : ℕ, (b^q)^n = b^(q * (n:ℝ)) := by
  refine ⟨fun _ hn => ENNReal.rpow_inv_natCast_pow hn b, ?_,
    fun q n => (ENNReal.rpow_mul_natCast b q n).symm⟩
  simpa only [one_div, Nat.cast_ofNat] using ENNReal.rpow_inv_natCast_pow
    (two_ne_zero : (2:ℕ) ≠ 0) b

theorem real_powers (a : ℝ) :
    (0 ≤ a → Real.sqrt a ^ 2 = a) ∧ (∀ n : ℕ, |a^n| = |a|^n) ∧
    (∀ m n : ℕ, (a^m)^n = a^(m*n)) ∧ ∀ n : ℕ, a^(n:ℝ) = a^n :=
  ⟨Real.sq_sqrt, abs_pow a, fun m n => (pow_mul a m n).symm, Real.rpow_natCast a⟩

/-! ## (6) Finite extended constants and sums -/

theorem ofReal_rules (p q : ℝ) :
    (0 < ENNReal.ofReal p ↔ 0 < p) ∧
    (p ≤ q → ENNReal.ofReal p ≤ ENNReal.ofReal q) ∧
    (0 ≤ p → 0 ≤ q → ENNReal.ofReal (p+q) = ENNReal.ofReal p + ENNReal.ofReal q) ∧
    (0 ≤ p → ENNReal.ofReal (p*q) = ENNReal.ofReal p * ENNReal.ofReal q) ∧
    (0 < q → ENNReal.ofReal (p/q) = ENNReal.ofReal p / ENNReal.ofReal q) :=
  ⟨ENNReal.ofReal_pos, ENNReal.ofReal_le_ofReal, ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_div_of_pos⟩

theorem toReal_rules (b : ℝ≥0∞) :
    0 ≤ b.toReal ∧ (b ≠ ⊤ → ENNReal.ofReal b.toReal = b) ∧
    (0 < b.toReal ↔ 0 < b ∧ b < ⊤) ∧
    ∀ q : ℝ, 0 ≤ q → b ≤ ENNReal.ofReal q → b.toReal ≤ q :=
  ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_toReal, ENNReal.toReal_pos_iff,
    fun _ => ENNReal.toReal_le_of_le_ofReal⟩

theorem positive_power {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < a^n ∧ 0 < ENNReal.ofReal (a^n) ∧ ENNReal.ofReal (a^n) < ⊤ :=
  ⟨pow_pos ha n, ENNReal.ofReal_pos.mpr (pow_pos ha n), ENNReal.ofReal_lt_top⟩

theorem extended_arithmetic (b c : ℝ≥0∞) :
    (b < ⊤ → c < ⊤ → b*c < ⊤) ∧ b ≤ b+c ∧ c ≤ b+c ∧
    ENNReal.ofReal 1 = 1 ∧ b / 1 = b :=
  ⟨ENNReal.mul_lt_top, le_self_add, le_add_self, ENNReal.ofReal_one, div_one b⟩

theorem sum_bounds {D : Type*} (f : D → ℝ≥0∞) (S : Finset D) :
    (∀ i ∈ S, f i ≤ ∑ j ∈ S, f j) ∧ ∀ T : Finset D, S ⊆ T → ∑ j ∈ S, f j ≤ ∑ j ∈ T, f j :=
  ⟨fun _ hi => Finset.single_le_sum_of_canonicallyOrdered hi,
    fun _ h => Finset.sum_le_sum_of_subset h⟩

theorem orders (m : ℕ) :
    (∀ j, j ∈ Finset.range (m+1) ↔ j ≤ m) ∧
    ∀ n, m ≤ n → Finset.range (m+1) ⊆ Finset.range (n+1) :=
  ⟨fun _ => Finset.mem_range.trans Nat.lt_succ_iff,
    fun _ h => Finset.range_mono (Nat.succ_le_succ h)⟩

/-- The finite initial sizes may have infinite summands. -/
theorem partial_sums (f : ℕ → ℝ≥0∞) :
    Monotone (fun m => ∑ j ∈ Finset.range (m+1), f j) :=
  fun m n h => (sum_bounds f _).2 _ ((orders m).2 n h)

/-! ## (7) Smooth maps, continuous powers and connected images -/

section Smooth
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U W : Set E} {V : Set F} {f : E → F} {g : F → G}

theorem smooth_restrict (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn f U ∧ Continuous (U.restrict f) ∧
    (∀ W ⊆ U, ContDiffOn ℝ ∞ f W) :=
  ⟨hf.continuousOn, (continuous_restrict_iff U f).mp hf.continuousOn,
    fun _ h => hf.mono h⟩

theorem smooth_at {x : E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x)) :
    ContDiffAt ℝ ∞ (g ∘ f) x := hg.comp x hf

theorem smooth_comp (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g V) (h : MapsTo f W V) :
    ContDiffOn ℝ ∞ (g ∘ f) W := hg.comp hf h

end Smooth

section Continuity
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem continuous_sqrt : Continuous Real.sqrt := Real.continuous_sqrt

theorem continuous_arithmetic {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (u+v) ∧ Continuous (u*v) := ⟨hu.add hv, hu.mul hv⟩

theorem continuous_nat_power {u : X → ℝ} (hu : Continuous u) (n : ℕ) :
    Continuous (u^n) := hu.pow n

theorem positive_real_power {w : ℝ} (hw : 0 < w) (q : ℝ) :
    0 < w^q := Real.rpow_pos_of_pos hw q

theorem continuous_power {w q : ℝ} (h : w ≠ 0 ∨ 0 ≤ q) :
    ContinuousAt (fun y : ℝ => y^q) w := Real.continuousAt_rpow_const w q h

theorem continuous_power_comp {u : X → ℝ} (hu : Continuous u) {q : ℝ}
    (h : ∀ x, u x ≠ 0 ∨ 0 ≤ q) : Continuous (fun x => u x ^ q) := hu.rpow_const h

theorem positive_weight {u : X → ℝ} (hu : Continuous u) (hp : ∀ x, 0 < u x) (q : ℝ) :
    Continuous (fun x => u x ^ q) ∧ ∀ x, 0 < u x ^ q :=
  ⟨continuous_power_comp hu (fun x => Or.inl (hp x).ne'), fun x => positive_real_power (hp x) _⟩

theorem connected_image [ConnectedSpace X] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : ConnectedSpace Y := hs.connectedSpace hf

end Continuity
end Background
end Curvature.Introduction
