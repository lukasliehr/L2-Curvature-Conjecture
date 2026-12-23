import Curvature.ProductSlab.Preliminary

/-!
# Real and imaginary parts of the energy norms

First part of `st:fd156-1:complex`. Every differentiated field is real linear in the scalar, so
its Hermitian length is `√(|U₁|² + |U₂|²)` for the real and imaginary parts. It dominates the
length of each part and is at most their sum. Norms with exponent at least one, suprema, sums
and norms in time preserve both comparisons.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test differentialSupport)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- A value on a complex test bounds its values on the parts and is at most their sum. -/
structure Parts (x x₁ x₂ : ℝ≥0∞) : Prop where
  left : x₁ ≤ x
  right : x₂ ≤ x
  le : x ≤ x₁ + x₂

namespace Parts

variable {x x₁ x₂ y y₁ y₂ : ℝ≥0∞}

theorem add (h : Parts x x₁ x₂) (k : Parts y y₁ y₂) : Parts (x + y) (x₁ + y₁) (x₂ + y₂) :=
  ⟨add_le_add h.left k.left,add_le_add h.right k.right,
    (add_le_add h.le k.le).trans_eq (add_add_add_comm _ _ _ _)⟩

theorem iSup {ι : Sort*} {F F₁ F₂ : ι → ℝ≥0∞} (h : ∀ i, Parts (F i) (F₁ i) (F₂ i)) :
    Parts (⨆ i, F i) (⨆ i, F₁ i) (⨆ i, F₂ i) :=
  ⟨iSup_mono fun i => (h i).left,iSup_mono fun i => (h i).right,
    iSup_le fun i => (h i).le.trans (add_le_add (le_iSup F₁ i) (le_iSup F₂ i))⟩

theorem sum {ι : Type*} (s : Finset ι) {F F₁ F₂ : ι → ℝ≥0∞} (h : ∀ i, Parts (F i) (F₁ i) (F₂ i)) :
    Parts (∑ i ∈ s, F i) (∑ i ∈ s, F₁ i) (∑ i ∈ s, F₂ i) :=
  ⟨Finset.sum_le_sum fun i _ => (h i).left,Finset.sum_le_sum fun i _ => (h i).right,
    (Finset.sum_le_sum fun i _ => (h i).le).trans_eq Finset.sum_add_distrib⟩

theorem time {S : ℝ} {W : Window S} {P : ℝ≥0∞} (hP : 1 ≤ P) {F F₁ F₂ : W.J → ℝ≥0∞}
    (h₁ : Measurable F₁) (h₂ : Measurable F₂) (h : ∀ t, Parts (F t) (F₁ t) (F₂ t)) :
    Parts (Framed.timeNorm W P F) (Framed.timeNorm W P F₁) (Framed.timeNorm W P F₂) :=
  ⟨Framed.timeNorm_mono fun t => (h t).left,Framed.timeNorm_mono fun t => (h t).right,
    (Framed.timeNorm_mono fun t => (h t).le).trans (Framed.timeNorm_add h₁ h₂ hP)⟩

theorem norm {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U U₁ U₂ : X → ℝ} (h : ∀ x, U x = √(U₁ x ^ 2 + U₂ x ^ 2)) (h₁ : ∀ x, 0 ≤ U₁ x)
    (h₂ : ∀ x, 0 ≤ U₂ x) (m₁ : AEStronglyMeasurable U₁ μ) (m₂ : AEStronglyMeasurable U₂ μ) :
    Parts (eLpNorm U p μ) (eLpNorm U₁ p μ) (eLpNorm U₂ p μ) := by
  refine ⟨eLpNorm_mono_real fun x => ?_,eLpNorm_mono_real fun x => ?_,
    (eLpNorm_mono_real fun x => ?_).trans (eLpNorm_add_le m₁ m₂ hp)⟩
  · rw [Real.norm_of_nonneg (h₁ x),h]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  · rw [Real.norm_of_nonneg (h₂ x),h]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  · rw [h,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (h₁ x) (h₂ x),?_⟩
    change _ ≤ (U₁ x + U₂ x) ^ 2
    nlinarith [mul_nonneg (h₁ x) (h₂ x)]

/-- The consequence for a bound that holds on both parts. -/
theorem bound (h : Parts x x₁ x₂) (k : Parts y y₁ y₂) {c : ℝ≥0∞} (l₁ : x₁ ≤ c * y₁)
    (l₂ : x₂ ≤ c * y₂) : x ≤ 2 * c * y := by
  refine h.le.trans ((add_le_add (l₁.trans (mul_le_mul_right k.left c))
    (l₂.trans (mul_le_mul_right k.right c))).trans_eq ?_)
  ring

theorem mul (h : Parts x x₁ x₂) (c : ℝ≥0∞) : Parts (c * x) (c * x₁) (c * x₂) :=
  ⟨mul_le_mul_right h.left c,mul_le_mul_right h.right c,
    (mul_le_mul_right h.le c).trans_eq (mul_add _ _ _)⟩

theorem finite (h : Parts x x₁ x₂) (h₁ : x₁ < ⊤) (h₂ : x₂ < ⊤) : x < ⊤ :=
  h.le.trans_lt (ENNReal.add_lt_top.mpr ⟨h₁,h₂⟩)

end Parts

section Lengths

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- The length of a real linear field in the scalar, continuous on smooth scalars. -/
structure IsLength (I : ModelWithCorners ℝ E H) (a : (M → ℝ) → M → ℝ) : Prop where
  nonneg : ∀ f p, 0 ≤ a f p
  zero : ∀ p, a (fun _ => 0) p = 0
  continuous : ∀ f, SmoothScalar I f → Continuous (a f)

/-- The length `|□f|`. -/
def boxLen (C : Connection.Setting I g t) (f : M → ℝ) (p : M) : ℝ := |C.box f p|

/-- The length `|[□,e_i]f|`. -/
def commLen (C : Connection.Setting I g t) (i : Fin 3) (f : M → ℝ) (p : M) : ℝ :=
  |boxComm C f i p|

variable (C : Connection.Setting I g t)

theorem zero_T : C.T (fun _ => 0) = fun _ => 0 := by
  funext p
  exact T_eq_zero C (constant_support 0 p)

theorem zero_d (i : Fin 3) : (fun q => C.d (fun _ => 0) q i) = fun _ => 0 := by
  funext p
  exact congrFun (d_eq_zero C (constant_support 0 p)) i

theorem length_grad : IsLength I (gradLen C) :=
  ⟨fun f p => gradLen_nonneg C f p,fun p => gradLen_zero C (constant_support 0 p),
    fun _ hf => gradLen_continuous C hf⟩

theorem length_time : IsLength I (timeLen C) :=
  ⟨fun f p => timeLen_nonneg C f p,fun p => timeLen_zero C (constant_support 0 p),
    fun _ hf => timeLen_continuous C hf⟩

theorem length_gradT : IsLength I fun f => gradLen C (C.T f) :=
  ⟨fun _ p => gradLen_nonneg C _ p,fun p => gradLen_T_zero C (constant_support 0 p),
    fun _ hf => gradLen_continuous C (smooth_T C hf)⟩

theorem length_second : IsLength I (secondLen C) :=
  ⟨fun _ _ => Real.sqrt_nonneg _,fun p => secondLen_zero C (constant_support 0 p),
    fun _ hf => secondLen_continuous C hf⟩

theorem length_hess : IsLength I (hessLen C) :=
  ⟨fun _ _ => Real.sqrt_nonneg _,fun p => hessLen_zero C (constant_support 0 p),
    fun _ hf => hessLen_continuous C hf⟩

theorem length_gradBox : IsLength I fun f => gradLen C (C.box f) :=
  ⟨fun _ p => gradLen_nonneg C _ p,fun p => by
    rw [box_constant C 0]
    exact gradLen_zero C (constant_support 0 p),
    fun _ hf => gradLen_continuous C (Atoms.smooth_box C hf)⟩

theorem length_box : IsLength I (boxLen C) :=
  ⟨fun _ _ => abs_nonneg _,fun p => by rw [boxLen,box_constant C 0,abs_zero],
    fun _ hf => (scalar_continuous (Atoms.smooth_box C hf)).abs⟩

theorem length_acc : IsLength I (lapseSecond C) :=
  ⟨fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _),fun p => by
    rw [lapseSecond,zero_T,zero_T,abs_zero,mul_zero],
    fun _ hf => lapseSecond_continuous C hf⟩

theorem length_comm (i : Fin 3) : IsLength I (commLen C i) :=
  ⟨fun _ _ => abs_nonneg _,fun p => by
    rw [commLen,boxComm,Connection.operatorComm,zero_d,box_constant C 0]
    simp only [congrFun (zero_d C i) p,sub_zero,abs_zero],
    fun _ hf => (boxComm_continuous C hf i).abs⟩

end Lengths

end Curvature.ProductSlab
