import Curvature.Connection.Temporal.Arrays
import Curvature.Connection.Temporal.Continuity.Slab

/-!
# Uniformly bounded families of Lebesgue paths

For `st:connection:temporal-norms:continuity`. A family of scalar fields, one for each member of
some class of data, is controlled in `L^p` if every member is a continuous path of slices in `L^p`
and the norms of all slices of all members have a common bound. This property is closed under finite
sums, products with reciprocal exponents and interpolation. Continuity and the dependence of the
constants are therefore proved together, and no constant has to be written.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Coulomb.Window (LpPath)

/-! ### Real paths -/

section Real

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p p₁ p₂ : ℝ≥0∞} {I : Set ℝ}
  {u v : ℝ → α → ℝ}

theorem path_congr (h : LpPath I p μ u) (he : ∀ t ∈ I, u t = v t) : LpPath I p μ v := by
  refine ⟨fun t ht => he t ht ▸ h.borel t ht,fun t ht => he t ht ▸ h.finite t ht,fun t ht => ?_⟩
  refine (h.continuous t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [he t ht,he s hs]

theorem path_add (hp : 1 ≤ p) (hu : LpPath I p μ u) (hv : LpPath I p μ v) :
    LpPath I p μ fun t x => u t x + v t x := by
  have mu (t : ℝ) (ht : t ∈ I) := (hu.borel t ht).aestronglyMeasurable (μ := μ)
  have mv (t : ℝ) (ht : t ∈ I) := (hv.borel t ht).aestronglyMeasurable (μ := μ)
  refine ⟨fun t ht => (hu.borel t ht).add (hv.borel t ht),fun t ht =>
    (eLpNorm_add_le (mu t ht) (mv t ht) hp).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hu.finite t ht,hv.finite t ht⟩),fun t ht => ?_⟩
  have hl := (hu.continuous t ht).add (hv.continuous t ht)
  rw [add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : ((fun x => u s x + v s x) - fun x => u t x + v t x) = (u s - u t) + (v s - v t) := by
    funext x
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  rw [he]
  exact eLpNorm_add_le ((mu s hs).sub (mu t ht)) ((mv s hs).sub (mv t ht)) hp

theorem path_zero : LpPath I p μ fun _ (_ : α) => (0:ℝ) := by
  refine ⟨fun _ _ => measurable_const,fun _ _ => ?_,fun t _ => ?_⟩
  · rw [eLpNorm_zero']
    exact ENNReal.zero_lt_top
  · simp only [sub_self,eLpNorm_zero]
    exact tendsto_const_nhds

/-- A constant path. -/
theorem path_fixed {w : α → ℝ} (hm : Measurable w) (hf : eLpNorm w p μ < ⊤) :
    LpPath I p μ fun _ => w := by
  refine ⟨fun _ _ => hm,fun _ _ => hf,fun t _ => ?_⟩
  simp only [sub_self,eLpNorm_zero]
  exact tendsto_const_nhds

theorem path_sum {ι : Type*} (s : Finset ι) (hp : 1 ≤ p) {U : ι → ℝ → α → ℝ}
    (h : ∀ i ∈ s, LpPath I p μ (U i)) : LpPath I p μ fun t x => ∑ i ∈ s, U i t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact path_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact path_add hp (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem path_mul (h : p₁⁻¹ + p₂⁻¹ = p⁻¹) (hp : 1 ≤ p) (hu : LpPath I p₁ μ u)
    (hv : LpPath I p₂ μ v) : LpPath I p μ fun t x => u t x * v t x :=
  hu.bilinear h hp (ContinuousLinearMap.mul ℝ ℝ) hv

theorem path_neg (h : LpPath I p μ u) : LpPath I p μ fun t x => -u t x := by
  refine ⟨fun t ht => (h.borel t ht).neg,fun t ht => ?_,fun t ht => ?_⟩
  · exact (eLpNorm_neg (u t) p μ).trans_lt (h.finite t ht)
  · refine (h.continuous t ht).congr fun s => ?_
    rw [← eLpNorm_neg (u s - u t)]
    refine congrArg (fun w => eLpNorm w p μ) (funext fun x => ?_)
    simp only [Pi.neg_apply,Pi.sub_apply]
    ring

theorem path_sub (hp : 1 ≤ p) (hu : LpPath I p μ u) (hv : LpPath I p μ v) :
    LpPath I p μ fun t x => u t x - v t x :=
  path_congr (path_add hp hu (path_neg hv)) fun _ _ => funext fun _ => (sub_eq_add_neg _ _).symm

/-- A path on a compact interval is bounded. -/
theorem path_bounded [Fact (1 ≤ p)] (hI : IsCompact I) (h : LpPath I p μ u) :
    ∃ K : ℝ≥0, ∀ t ∈ I, eLpNorm (u t) p μ ≤ K := by
  obtain ⟨w,hw,hc⟩ := (Coulomb.Window.lpPath_iff h.borel).mp h
  obtain ⟨K,hK⟩ := hI.exists_bound_of_continuousOn hc
  refine ⟨K.toNNReal,fun t ht => ?_⟩
  rw [← eLpNorm_congr_ae (hw t ht),← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK t ht)

end Real

/-- The interpolation weight between two exponents. -/
theorem exists_weight {p₁ p p₂ : ℝ≥0∞} (h₀ : p₁ ≠ 0) (h₁ : p₁ ≤ p) (h₂ : p ≤ p₂) :
    ∃ θ ∈ Icc (0:ℝ) 1, ENNReal.ofReal (1 - θ) / p₁ + ENNReal.ofReal θ / p₂ = p⁻¹ := by
  have hx : p₁⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr h₀
  have hm : p⁻¹ ≤ p₁⁻¹ := ENNReal.inv_le_inv.mpr h₁
  have hy : p₂⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr h₂
  have hm' : p⁻¹ ≠ ⊤ := ne_top_of_le_ne_top hx hm
  have hy' : p₂⁻¹ ≠ ⊤ := ne_top_of_le_ne_top hm' hy
  have rm := ENNReal.toReal_mono hx hm
  have ry := ENNReal.toReal_mono hm' hy
  obtain ⟨θ,hθ,he⟩ : ∃ θ ∈ Icc (0:ℝ) 1,
      (1 - θ) * p₁⁻¹.toReal + θ * p₂⁻¹.toReal = p⁻¹.toReal := by
    rcases (ry.trans rm).eq_or_lt with h | h
    · exact ⟨0,left_mem_Icc.mpr zero_le_one,by linarith⟩
    · have hd : 0 < p₁⁻¹.toReal - p₂⁻¹.toReal := sub_pos.mpr h
      refine ⟨(p₁⁻¹.toReal - p⁻¹.toReal) / (p₁⁻¹.toReal - p₂⁻¹.toReal),
        ⟨div_nonneg (sub_nonneg.mpr rm) hd.le,(div_le_one hd).mpr (by linarith)⟩,?_⟩
      field_simp
      ring
  refine ⟨θ,hθ,?_⟩
  rw [div_eq_mul_inv,div_eq_mul_inv,← ENNReal.ofReal_toReal hx,← ENNReal.ofReal_toReal hy',
    ← ENNReal.ofReal_toReal hm',← ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2),
    ← ENNReal.ofReal_mul hθ.1,← ENNReal.ofReal_add
      (mul_nonneg (sub_nonneg.mpr hθ.2) ENNReal.toReal_nonneg)
      (mul_nonneg hθ.1 ENNReal.toReal_nonneg),he]

/-! ### Families -/

variable {D : Type*} {S : D → Slab} {p p₁ p₂ q : ℝ≥0∞} {F G : D → Event → ℝ}

/-- The slices of all members are continuous in `L^p` and have a common bound. -/
structure Unif (S : D → Slab) (p : ℝ≥0∞) (F : D → Event → ℝ) : Prop where
  path : ∀ d, LpPath (S d).J p volume fun t (x : X) => F d (t,x)
  bound : ∃ K : ℝ≥0, ∀ d, ∀ t ∈ (S d).J, eLpNorm (fun x : X => F d (t,x)) p volume ≤ K

namespace Unif

theorem congr (h : Unif S p F) (he : ∀ d, EqOn (F d) (G d) (S d).Ω) : Unif S p G := by
  obtain ⟨K,hK⟩ := h.bound
  have e (d : D) (t : ℝ) (ht : t ∈ (S d).J) := Slab.slice_congr ht (he d)
  exact ⟨fun d => path_congr (h.path d) (e d),K,fun d t ht => e d t ht ▸ hK d t ht⟩

theorem add (hp : 1 ≤ p) (hF : Unif S p F) (hG : Unif S p G) :
    Unif S p fun d z => F d z + G d z := by
  obtain ⟨K,hK⟩ := hF.bound
  obtain ⟨L,hL⟩ := hG.bound
  refine ⟨fun d => path_add hp (hF.path d) (hG.path d),K + L,fun d t ht => ?_⟩
  refine (eLpNorm_add_le ((hF.path d).borel t ht).aestronglyMeasurable
    ((hG.path d).borel t ht).aestronglyMeasurable hp).trans ?_
  rw [ENNReal.coe_add]
  exact add_le_add (hK d t ht) (hL d t ht)

theorem zero : Unif S p fun _ _ => 0 :=
  ⟨fun _ => path_zero,0,fun _ _ _ => by rw [eLpNorm_zero']; exact zero_le⟩

theorem sum {ι : Type*} (s : Finset ι) (hp : 1 ≤ p) {U : ι → D → Event → ℝ}
    (h : ∀ i ∈ s, Unif S p (U i)) : Unif S p fun d z => ∑ i ∈ s, U i d z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add hp (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul (h : p₁⁻¹ + p₂⁻¹ = p⁻¹) (hp : 1 ≤ p) (hF : Unif S p₁ F) (hG : Unif S p₂ G) :
    Unif S p fun d z => F d z * G d z := by
  obtain ⟨K,hK⟩ := hF.bound
  obtain ⟨L,hL⟩ := hG.bound
  refine ⟨fun d => path_mul h hp (hF.path d) (hG.path d),K * L,fun d t ht => ?_⟩
  refine (holder_bound h (B := fun a b : ℝ => a * b) (fun a b => (norm_mul a b).le)
    ((hF.path d).borel t ht).aestronglyMeasurable
    ((hG.path d).borel t ht).aestronglyMeasurable).trans ?_
  rw [ENNReal.coe_mul]
  exact mul_le_mul' (hK d t ht) (hL d t ht)

/-- A bounded factor on the left or on the right keeps the exponent. -/
theorem top_mul (hp : 1 ≤ p) (hF : Unif S ⊤ F) (hG : Unif S p G) :
    Unif S p fun d z => F d z * G d z := mul (by simp) hp hF hG

theorem mul_top (hp : 1 ≤ p) (hF : Unif S p F) (hG : Unif S ⊤ G) :
    Unif S p fun d z => F d z * G d z := mul (by simp) hp hF hG

theorem const (c : ℝ) : Unif S ⊤ fun _ _ => c := by
  have hc : eLpNorm (fun _ : X => c) ⊤ volume ≤ (‖c‖₊ : ℝ≥0) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun _ => le_rfl)
  exact ⟨fun _ => path_fixed measurable_const (hc.trans_lt ENNReal.coe_lt_top),_,
    fun _ _ _ => hc⟩

theorem const_mul (hp : 1 ≤ p) (c : ℝ) (hF : Unif S p F) : Unif S p fun d z => c * F d z :=
  top_mul hp (const c) hF

theorem neg (hp : 1 ≤ p) (hF : Unif S p F) : Unif S p fun d z => -F d z :=
  (const_mul hp (-1) hF).congr fun _ _ _ => neg_one_mul _

theorem sub (hp : 1 ≤ p) (hF : Unif S p F) (hG : Unif S p G) :
    Unif S p fun d z => F d z - G d z :=
  (add hp hF (neg hp hG)).congr fun _ _ _ => (sub_eq_add_neg _ _).symm

/-- Interpolation between two exponents. -/
theorem between (h₀ : p₁ ≠ 0) (h₁ : p₁ ≤ p) (h₂ : p ≤ p₂) (hF : Unif S p₁ F)
    (hG : Unif S p₂ F) : Unif S p F := by
  obtain ⟨θ,hθ,he⟩ := exists_weight h₀ h₁ h₂
  obtain ⟨K,hK⟩ := hF.bound
  obtain ⟨L,hL⟩ := hG.bound
  refine ⟨fun d => (hF.path d).between hθ he (hG.path d),max K L,fun d t ht => ?_⟩
  refine (Sequence.interpolation (μ := volume) ((hF.path d).borel t ht).norm hθ he).trans ?_
  have hK' := (hK d t ht).trans (ENNReal.coe_le_coe.mpr (le_max_left K L))
  have hL' := (hL d t ht).trans (ENNReal.coe_le_coe.mpr (le_max_right K L))
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hK' (sub_nonneg.mpr hθ.2))
    (ENNReal.rpow_le_rpow hL' hθ.1)).trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hθ.2) hθ.1,sub_add_cancel,
    ENNReal.rpow_one]

/-- A linear estimate of the slices and of their differences carries control over. -/
theorem of_estimate {ι : Type*} [Fintype ι] {r : ι → ℝ≥0∞} {U : ι → D → Event → ℝ} (C : ℝ≥0)
    (hF : ∀ d, ∀ t ∈ (S d).J, Measurable fun x : X => F d (t,x)) (hU : ∀ i, Unif S (r i) (U i))
    (h₁ : ∀ d, ∀ t ∈ (S d).J, eLpNorm (fun x : X => F d (t,x)) q volume ≤
      C * ∑ i, eLpNorm (fun x : X => U i d (t,x)) (r i) volume)
    (h₂ : ∀ d, ∀ t ∈ (S d).J, ∀ s ∈ (S d).J,
      eLpNorm (fun x : X => F d (s,x) - F d (t,x)) q volume ≤
        C * ∑ i, eLpNorm (fun x : X => U i d (s,x) - U i d (t,x)) (r i) volume) :
    Unif S q F := by
  choose K hK using fun i => (hU i).bound
  have hb (d : D) (t : ℝ) (ht : t ∈ (S d).J) :
      eLpNorm (fun x : X => F d (t,x)) q volume ≤ (C * ∑ i, K i : ℝ≥0) := by
    refine (h₁ d t ht).trans ?_
    rw [ENNReal.coe_mul,ENNReal.ofNNReal_finsetSum]
    exact mul_le_mul_right (Finset.sum_le_sum fun i _ => hK i d t ht) _
  refine ⟨fun d => ⟨hF d,fun t ht => (hb d t ht).trans_lt ENNReal.coe_lt_top,fun t ht => ?_⟩,_,hb⟩
  have hs : Tendsto (fun s => ∑ i, eLpNorm (fun x : X => U i d (s,x) - U i d (t,x)) (r i) volume)
      (𝓝[(S d).J] t) (𝓝 0) := by
    have h := tendsto_finsetSum (s := Finset.univ) (f := fun i s =>
      eLpNorm (fun x : X => U i d (s,x) - U i d (t,x)) (r i) volume) (a := fun _ => 0)
        (x := 𝓝[(S d).J] t) fun i _ => ((hU i).path d).continuous t ht
    rwa [Finset.sum_const_zero] at h
  have hc := ENNReal.Tendsto.const_mul hs (Or.inr (ENNReal.coe_ne_top (r := C)))
  rw [mul_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact h₂ d t ht s hs'

theorem memLp (h : Unif S p F) {d : D} {t : ℝ} (ht : t ∈ (S d).J) :
    MemLp (fun x : X => F d (t,x)) p volume :=
  ⟨((h.path d).borel t ht).aestronglyMeasurable,(h.path d).finite t ht⟩

/-- One bound for finitely many controlled families. -/
theorem common {ι : Type*} [Fintype ι] {r : ι → ℝ≥0∞} {U : ι → D → Event → ℝ}
    (h : ∀ i, Unif S (r i) (U i)) : ∃ K : ℝ≥0, ∀ i d, ∀ t ∈ (S d).J,
      eLpNorm (fun x : X => U i d (t,x)) (r i) volume ≤ K := by
  choose K hK using fun i => (h i).bound
  exact ⟨∑ i, K i,fun i d t ht => (hK i d t ht).trans
    (ENNReal.coe_le_coe.mpr (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)))⟩

end Unif

/-! ### Fields with a controlled time derivative -/

/-- A smooth family controlled in `L^p` together with its time derivative. -/
structure Rated (S : D → Slab) (p : ℝ≥0∞) (F : D → Event → ℝ) : Prop where
  smooth : ∀ d, ChartSmooth (S d).Ω (F d)
  value : Unif S p F
  rate : Unif S p fun d => (S d).dt (F d)

/-- A smooth bounded family with spatial derivatives controlled in `L^p`. -/
structure Spaced (S : D → Slab) (p : ℝ≥0∞) (F : D → Event → ℝ) : Prop where
  smooth : ∀ d, ChartSmooth (S d).Ω (F d)
  value : Unif S ⊤ F
  part : ∀ γ, Unif S p fun d => (S d).dx γ (F d)

namespace Rated

theorem congr (h : Rated S p F) (he : ∀ d, EqOn (F d) (G d) (S d).Ω) : Rated S p G :=
  ⟨fun d => (h.smooth d).congr (he d).symm,h.value.congr he,
    h.rate.congr fun d => Slab.der_congr (he d)⟩

theorem mul (h : p₁⁻¹ + p₂⁻¹ = p⁻¹) (hp : 1 ≤ p) (hF : Rated S p₁ F) (hG : Rated S p₂ G) :
    Rated S p fun d z => F d z * G d z :=
  ⟨fun d => (hF.smooth d).mul (hG.smooth d),hF.value.mul h hp hG.value,
    ((hF.rate.mul h hp hG.value).add hp (hF.value.mul h hp hG.rate)).congr fun d =>
      (Slab.der_mul (hF.smooth d) (hG.smooth d)).symm⟩

theorem top_mul (hp : 1 ≤ p) (hF : Rated S ⊤ F) (hG : Rated S p G) :
    Rated S p fun d z => F d z * G d z := mul (by simp) hp hF hG

theorem mul_top (hp : 1 ≤ p) (hF : Rated S p F) (hG : Rated S ⊤ G) :
    Rated S p fun d z => F d z * G d z := mul (by simp) hp hF hG

theorem add (hp : 1 ≤ p) (hF : Rated S p F) (hG : Rated S p G) :
    Rated S p fun d z => F d z + G d z :=
  ⟨fun d => (hF.smooth d).add (hG.smooth d),hF.value.add hp hG.value,
    (hF.rate.add hp hG.rate).congr fun d => (Slab.der_add (hF.smooth d) (hG.smooth d)).symm⟩

theorem const (c : ℝ) : Rated S ⊤ fun _ _ => c := by
  refine ⟨fun _ => .const c,Unif.const c,?_⟩
  simp only [Slab.der_const]
  exact Unif.zero

theorem const_mul (hp : 1 ≤ p) (c : ℝ) (hF : Rated S p F) : Rated S p fun d z => c * F d z :=
  top_mul hp (const c) hF

theorem sum {ι : Type*} (s : Finset ι) (hp : 1 ≤ p) {U : ι → D → Event → ℝ}
    (h : ∀ i ∈ s, Rated S p (U i)) : Rated S p fun d z => ∑ i ∈ s, U i d z :=
  ⟨fun d => .sum s fun i hi => (h i hi).smooth d,Unif.sum s hp fun i hi => (h i hi).value,
    (Unif.sum s hp fun i hi => (h i hi).rate).congr fun d =>
      (Slab.der_sum s fun i hi => (h i hi).smooth d).symm⟩

end Rated

namespace Spaced

theorem congr (h : Spaced S p F) (he : ∀ d, EqOn (F d) (G d) (S d).Ω) : Spaced S p G :=
  ⟨fun d => (h.smooth d).congr (he d).symm,h.value.congr he,
    fun γ => (h.part γ).congr fun d => Slab.der_congr (he d)⟩

theorem mul (hp : 1 ≤ p) (hF : Spaced S p F) (hG : Spaced S p G) :
    Spaced S p fun d z => F d z * G d z :=
  ⟨fun d => (hF.smooth d).mul (hG.smooth d),hF.value.mul (by simp) le_top hG.value,fun γ =>
    (((hF.part γ).mul_top hp hG.value).add hp (hF.value.top_mul hp (hG.part γ))).congr fun d =>
      (Slab.der_mul (hF.smooth d) (hG.smooth d)).symm⟩

theorem add (hp : 1 ≤ p) (hF : Spaced S p F) (hG : Spaced S p G) :
    Spaced S p fun d z => F d z + G d z :=
  ⟨fun d => (hF.smooth d).add (hG.smooth d),hF.value.add le_top hG.value,fun γ =>
    ((hF.part γ).add hp (hG.part γ)).congr fun d =>
      (Slab.der_add (hF.smooth d) (hG.smooth d)).symm⟩

theorem sum {ι : Type*} (s : Finset ι) (hp : 1 ≤ p) {U : ι → D → Event → ℝ}
    (h : ∀ i ∈ s, Spaced S p (U i)) : Spaced S p fun d z => ∑ i ∈ s, U i d z :=
  ⟨fun d => .sum s fun i hi => (h i hi).smooth d,Unif.sum s le_top fun i hi => (h i hi).value,
    fun γ => (Unif.sum s hp fun i hi => (h i hi).part γ).congr fun d =>
      (Slab.der_sum s fun i hi => (h i hi).smooth d).symm⟩

end Spaced

end Curvature.Connection.Temporal.Continuity
