import Curvature.Cartan.MixedNorms.Sizes
import Curvature.Cartan.Remainder.Components
import Curvature.Cartan.Remainder.Norms
import Curvature.Recovery.Background
import Curvature.Recovery.Order.Cut

/-!
# Slice norms of the remainder

Lemma `st:cartan-wave:remainder`, second part. On a leaf the four magnitudes `|TE|`, `|dE|`, `|dA₀|`
and `|𝐀|²` are continuous. The strong bound uses the extended triangle inequality, and the weak
bound uses the finite sum in the weak norm with four terms and `‖u‖_{3,∞} ≤ ‖u‖₃`. The estimates
hold on every leaf of a slab in the extended nonnegative reals, for the leaves of a framed slab and
for the levels of a reference slab with their volumes.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold NNReal Topology
noncomputable section

namespace Curvature.Cartan.Remainder

open Connection (Setting)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Harmonic (X)
open Recovery (FramedSlab Leaves SmoothArray connectionField curlError fields_smooth grad
  measurable_length temporalField time)
open Temporal (Leaf inclusion)

/-! ### The weak norm on a leaf -/

section Weak

variable {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)] {M κ : Type*}
  [Fintype κ] (ℓ : Leaves J P M) {U V : M → κ → ℝ}

private theorem nnnorm_coe (r : ℝ≥0) : ((‖r‖₊ : ℝ≥0) : ℝ) = r := by simp

/-- The weak norm `‖U(s)‖_{3,∞}` of the length of an array on the leaf at the time `s`. -/
def weakSlice (U : M → κ → ℝ) (s : J) : ℝ≥0∞ :=
  Lorentz.weak (ℓ.measure s) (fun x => arrayNorm (U (ℓ.map s x))) 3

/-- The weak norm is the supremum over the strict superlevel sets. -/
theorem weakSlice_eq (U : M → κ → ℝ) (s : J) : weakSlice ℓ U s =
    ⨆ (l : ℝ) (_ : 0 < l), ENNReal.ofReal l *
      ℓ.measure s {x | l < arrayNorm (U (ℓ.map s x))} ^ (1/3:ℝ) := by
  refine (weak_three_eq _).trans (iSup_congr fun l => iSup_congr fun _ => ?_)
  simp only [Real.norm_of_nonneg (arrayNorm_nonneg _)]

/-- The weak norm is the size of the reference slab for the length of the array. -/
theorem weakSlice_size (U : M → κ → ℝ) (s : J) : weakSlice ℓ U s =
    Mixed.Size.weakThree.eval (ℓ.measure s) fun x => (arrayNorm (U (ℓ.map s x))).toNNReal :=
  congrFun (Lorentz.weak_congr (.of_forall fun x => NNReal.eq (by
    rw [nnnorm_coe,coe_nnnorm,Real.norm_of_nonneg (arrayNorm_nonneg _),
      Real.coe_toNNReal _ (arrayNorm_nonneg _)]))) 3

theorem weakSlice_congr {s : J} (h : ∀ x, arrayNorm (U (ℓ.map s x)) = arrayNorm (V (ℓ.map s x))) :
    weakSlice ℓ U s = weakSlice ℓ V s := by
  rw [weakSlice,weakSlice]
  exact congrArg (fun f : P s → ℝ => Lorentz.weak (ℓ.measure s) f 3) (funext h)

end Weak

/-! ### Sums of magnitudes -/

section Sums

variable {N : Type*} [MeasurableSpace N] {μ : Measure N}

/-- The norm of a square is the square of the norm at the double exponent. -/
theorem square_norm {f : N → ℝ} (p : ℝ≥0∞) :
    eLpNorm (fun x => f x ^ 2) p μ = eLpNorm f (p * 2) μ ^ 2 := by
  have h := Recovery.length_power (μ := μ) f two_pos p
  rw [ENNReal.ofReal_ofNat,ENNReal.rpow_two] at h
  rw [← h]
  exact congrArg (eLpNorm · p μ) (funext fun x => by
    rw [Real.rpow_two,Real.norm_eq_abs,sq_abs])

variable {f a b c d : N → ℝ}

/-- The strong norm of a function that is bounded by four times a sum with a square. -/
theorem strong_four (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hd : Measurable d) (h : ∀ x, ‖f x‖ ≤ 4 * (a x + b x + c x + d x ^ 2)) :
    eLpNorm f 3 μ ≤ 4 * (eLpNorm a 3 μ + eLpNorm b 3 μ + eLpNorm c 3 μ + eLpNorm d 6 μ ^ 2) := by
  have h₁ : (1:ℝ≥0∞) ≤ 3 := by norm_num
  have h₂ : eLpNorm (fun x => d x ^ 2) 3 μ = eLpNorm d 6 μ ^ 2 := by
    rw [square_norm,show (3:ℝ≥0∞) * 2 = 6 by norm_num]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 4) (g := a + b + c + fun x => d x ^ 2)
    (.of_forall fun x => (h x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)))
    3).trans ?_
  rw [ENNReal.ofReal_ofNat,← h₂]
  refine mul_le_mul_right ?_ _
  refine (eLpNorm_add_le ((ha.add hb).add hc).aestronglyMeasurable
    (hd.pow_const 2).aestronglyMeasurable h₁).trans (add_le_add_left ?_ _)
  refine (eLpNorm_add_le (ha.add hb).aestronglyMeasurable hc.aestronglyMeasurable h₁).trans
    (add_le_add_left ?_ _)
  exact eLpNorm_add_le ha.aestronglyMeasurable hb.aestronglyMeasurable h₁

/-- The weak norm in the same situation. Only the first term keeps its weak norm. -/
theorem weak_four (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (h : ∀ x, ‖f x‖ ≤ 4 * (a x + b x + c x + d x ^ 2)) :
    Lorentz.weak μ f 3 ≤
      16 * (Lorentz.weak μ a 3 + eLpNorm b 3 μ + eLpNorm c 3 μ + eLpNorm d 6 μ ^ 2) := by
  let u : Fin 4 → N → ℝ := ![a,b,c,fun x => d x ^ 2]
  let m (x : N) : ℝ≥0 := ∑ i, ‖u i x‖₊
  have hu (x : N) : ∑ i, ‖u i x‖ = ‖a x‖ + ‖b x‖ + ‖c x‖ + ‖d x ^ 2‖ := Fin.sum_univ_four _
  have h₁ : Lorentz.weak μ f 3 ≤ Lorentz.weak μ (fun x => (4:ℝ≥0) * m x) 3 := by
    refine Lorentz.weak_mono (.of_forall fun x => ?_) 3
    refine NNReal.coe_le_coe.mp ?_
    rw [nnnorm_coe,coe_nnnorm,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_sum]
    simp only [coe_nnnorm]
    rw [hu]
    refine (h x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    linarith only [Real.le_norm_self (a x),Real.le_norm_self (b x),Real.le_norm_self (c x),
      Real.le_norm_self (d x ^ 2)]
  have h₂ : Lorentz.weak μ m 3 ≤ (Fintype.card (Fin 4) : ℝ≥0∞) * ∑ i, Lorentz.weak μ (u i) 3 :=
    weak_le_sum (.of_forall fun x => le_of_eq (NNReal.eq (nnnorm_coe _)))
  have h₃ : eLpNorm (fun x => d x ^ 2) 3 μ = eLpNorm d 6 μ ^ 2 := by
    rw [square_norm,show (3:ℝ≥0∞) * 2 = 6 by norm_num]
  have h₄ : ∑ i, Lorentz.weak μ (u i) 3 ≤
      Lorentz.weak μ a 3 + eLpNorm b 3 μ + eLpNorm c 3 μ + eLpNorm d 6 μ ^ 2 := by
    rw [Fin.sum_univ_four,← h₃]
    exact add_le_add (add_le_add (add_le_add_right (weak_three_le_strong hb.enorm) _)
      (weak_three_le_strong hc.enorm)) (weak_three_le_strong (hd.pow_const 2).enorm)
  rw [Fintype.card_fin] at h₂
  calc
    _ ≤ _ := h₁
    _ = (4:ℝ≥0) * Lorentz.weak μ m 3 := weak_mul_le
    _ ≤ 4 * (4 * (Lorentz.weak μ a 3 + eLpNorm b 3 μ + eLpNorm c 3 μ + eLpNorm d 6 μ ^ 2)) := by
      rw [ENNReal.coe_ofNat]
      exact mul_le_mul_right (h₂.trans (mul_le_mul_right h₄ _)) _
    _ = _ := by
      rw [← mul_assoc]
      norm_num

end Sums

/-! ### The leaves of a slab -/

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} (B : Potential I M)

/-- **The slice norms of the remainder** on leaves with continuous inclusions. -/
theorem slices_le {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)]
    [∀ s, TopologicalSpace (P s)] [∀ s, BorelSpace (P s)] (ℓ : Leaves J P M)
    (hℓ : ∀ s, Continuous (ℓ.map s)) (s : J) :
    ℓ.slice 3 (remainderArray B C) s ≤ 4 * (ℓ.slice 3 (time C (curlError C B.B)) s +
      ℓ.slice 3 (grad C (curlError C B.B)) s + ℓ.slice 3 (grad C (temporalField C)) s +
        ℓ.slice 6 (connectionField C) s ^ 2) ∧
    weakSlice ℓ (remainderArray B C) s ≤ 16 * (weakSlice ℓ (time C (curlError C B.B)) s +
      ℓ.slice 3 (grad C (curlError C B.B)) s + ℓ.slice 3 (grad C (temporalField C)) s +
        ℓ.slice 6 (connectionField C) s ^ 2) := by
  have hm {κ : Type} [Fintype κ] {U : M → κ → ℝ} (hU : SmoothArray I U) :
      Measurable fun x => arrayNorm (U (ℓ.map s x)) :=
    measurable_length (hU.continuous.comp (hℓ s)).measurable
  have he := Recovery.curlError_smooth C B.smooth
  obtain ⟨-,h₀,h₁,-⟩ := fields_smooth C
  have hb (x : P s) := (Real.norm_of_nonneg (arrayNorm_nonneg _)).trans_le
    (remainder_le B C (ℓ.map s x))
  exact ⟨strong_four (hm he.time) (hm he.grad) (hm h₀.grad) (hm h₁) hb,
    weak_four (hm he.grad) (hm h₀.grad) (hm h₁) hb⟩

end Slab

section Framed

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t}

/-- The slice norms of the remainder on a framed slab. -/
theorem framed_slices {J : Time.Interval} {P : J → Type*} [∀ s, TopologicalSpace (P s)]
    [∀ s, ChartedSpace X (P s)] [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, MeasurableSpace (P s)]
    [∀ s, BorelSpace (P s)] [∀ s, SecondCountableTopology (P s)] {j : ∀ s, P s → M}
    (h : FramedSlab C J P j) (B : Potential I M) (s : J) :
    h.leaves.slice 3 (remainderArray B C) s ≤ 4 * (h.leaves.slice 3 (time C (curlError C B.B)) s +
      h.leaves.slice 3 (grad C (curlError C B.B)) s +
        h.leaves.slice 3 (grad C (temporalField C)) s +
          h.leaves.slice 6 (connectionField C) s ^ 2) ∧
    weakSlice h.leaves (remainderArray B C) s ≤
      16 * (weakSlice h.leaves (time C (curlError C B.B)) s +
        h.leaves.slice 3 (grad C (curlError C B.B)) s +
          h.leaves.slice 3 (grad C (temporalField C)) s +
            h.leaves.slice 6 (connectionField C) s ^ 2) :=
  slices_le B h.leaves (fun s => (h.level s).smooth.continuous) s

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {J : Time.Domain} {a : J}
  {b : ℝ} [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
  {Φ : ℝ × Leaf J t a → M} (h : ReferenceSlab C J a b Φ)

/-- The levels of a reference slab with their volumes. -/
def referenceLeaves : Leaves J.toInterval (Leaf J t) M where
  map := inclusion J t
  measure := h.μ
  lapse := lapse I g t

local instance leafCountable (s : J) : SecondCountableTopology (Leaf J t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The leaves of a nonempty reference slab are its leaves as a framed slab. -/
theorem referenceLeaves_framed [Nonempty M] : referenceLeaves h = h.framed.leaves := rfl

/-- **Components and norms of the remainder, slices.** The bounds hold for every time of the
reference slab in the extended nonnegative reals. -/
theorem reference_slices (B : Potential I M) (s : J) :
    (referenceLeaves h).slice 3 (remainderArray B C) s ≤
      4 * ((referenceLeaves h).slice 3 (time C (curlError C B.B)) s +
        (referenceLeaves h).slice 3 (grad C (curlError C B.B)) s +
          (referenceLeaves h).slice 3 (grad C (temporalField C)) s +
            (referenceLeaves h).slice 6 (connectionField C) s ^ 2) ∧
    weakSlice (referenceLeaves h) (remainderArray B C) s ≤
      16 * (weakSlice (referenceLeaves h) (time C (curlError C B.B)) s +
        (referenceLeaves h).slice 3 (grad C (curlError C B.B)) s +
          (referenceLeaves h).slice 3 (grad C (temporalField C)) s +
            (referenceLeaves h).slice 6 (connectionField C) s ^ 2) :=
  slices_le B (referenceLeaves h) (fun _ => continuous_subtype_val) s

end Framed

end Curvature.Cartan.Remainder
