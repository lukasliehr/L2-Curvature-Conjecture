import Curvature.LowReference.Potential

/-!
# Ordered differentiations

Lemma `st:fd180-8:words`. A letter is one of `T = e₀, e₁, e₂, e₃`, a word is a list of letters and
acts on scalar fields by composition, the last letter first. On `ℬ` a spatial letter
`e_i f = X_i^p D_p f` gives a field in `ℋ`, and `T f = n⁻¹ ∂_t f` preserves `ℋ`, `ℬ` and `𝒩`. The
time derivatives of `n, n⁻¹, X` are in `𝒩`. The claims on the words follow by induction.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Matrix Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.LowReference

open Bel (ChartPoint ChartSmooth)
open Harmonic (X)
open Optical.Lapse (Framed slab)
open Sobolev (axis)

/-! ### Letters and words -/

section Letters

variable {S : ℝ} (B : Framed S)

/-- The derivative of a scalar field along `e_μ`, with `e₀ = T`. -/
def letter (μ : Fin 4) (f : ChartPoint → ℝ) (z : ChartPoint) : ℝ :=
  fderivWithin ℝ f (slab S) z (B.e μ z)

/-- The word `Z₁ Z₂ ⋯ Z_k` acts as `Z₁(Z₂(⋯ (Z_k f)))`. The empty word is the identity. -/
def word (w : List (Fin 4)) (f : ChartPoint → ℝ) : ChartPoint → ℝ := w.foldr (letter B) f

theorem word_nil (f : ChartPoint → ℝ) : word B [] f = f := rfl

theorem word_cons (μ : Fin 4) (w : List (Fin 4)) (f : ChartPoint → ℝ) :
    word B (μ :: w) f = letter B μ (word B w f) := rfl

theorem word_append (v w : List (Fin 4)) (f : ChartPoint → ℝ) :
    word B (v ++ w) f = word B v (word B w f) := List.foldr_append ..

/-- The letter `e₀` is the derivative along the unit normal. -/
theorem letter_zero {z : ChartPoint} (hz : z ∈ slab S) (f : ChartPoint → ℝ) :
    letter B 0 f z = fderivWithin ℝ f (slab S) z (B.T z) := by rw [letter, B.e_zero hz]

theorem letter_congr {f g : ChartPoint → ℝ} (h : EqOn f g (slab S)) (μ : Fin 4) :
    EqOn (letter B μ f) (letter B μ g) (slab S) := fun z hz => by
  rw [letter, letter, fderivWithin_congr h (h hz)]

/-- `e_i f = X_i^p D_p f`. -/
theorem letter_space {f : ChartPoint → ℝ} (hf : ChartSmooth (window 0 S) f) (i : Fin 3)
    {z : ChartPoint} (hz : z ∈ slab S) :
    letter B i.succ f z = ∑ p, (B.e i.succ z).2 p * spacePartial p f z := by
  have h := direction_sum hf hz (B.e i.succ z).2
  rw [← B.e_succ hz i] at h
  exact h

/-- `T f = n⁻¹ ∂_t f`. -/
theorem letter_time {f : ChartPoint → ℝ} (hf : ChartSmooth (window 0 S) f) {z : ChartPoint}
    (hz : z ∈ slab S) : letter B 0 f z = (B.n z)⁻¹ * timeDerivative 0 S f z := by
  have h : B.T z = (B.n z)⁻¹ • ((1:ℝ),(0:X)) := by
    rw [Optical.Lapse.Fields.T, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  rw [letter_zero B hz, h, map_smul, timeDerivative_eq B.length hf hz]
  rfl

/-- The curl `(curl B)_i = ∑ ε_{ijl} e_j B_l` of a triple of matrix fields. -/
def matrixCurl (P : Fin 3 → ChartPoint → Connection.Mat) (i : Fin 3) (z : ChartPoint) :
    Connection.Mat :=
  Matrix.of fun α β => ∑ j : Fin 3, ∑ l, WeylArray.epsilon i j l *
    letter B j.succ (fun y => P l y α β) z

theorem matrixCurl_connection : matrixCurl B (fun l z => B.A l.succ z) = curl B := rfl

/-- The remainder `E₀ = A - curl B`. -/
def curlRemainder (P : Fin 3 → ChartPoint → Connection.Mat) (i : Fin 3) (z : ChartPoint) :
    Connection.Mat := B.A i.succ z - matrixCurl B P i z

end Letters

namespace JetData

variable {S Λ : ℝ} (D : JetData S Λ) {f : ChartPoint → ℝ}

/-! ### The action on the classes -/

theorem space_letter (hf : ClassB 0 S f) (i : Fin 3) : ClassH 0 S (letter D.toFramed i.succ f) :=
  (ClassH.sum Finset.univ fun p _ => ClassH.mul (D.frame_entry p i).bounded (hf.partialH p)).congr
    fun _ hz => letter_space D.toFramed hf.bounded.smooth i hz

theorem time_letterH (hf : ClassH 0 S f) : ClassH 0 S (letter D.toFramed 0 f) :=
  (ClassH.mul D.reciprocal_class.bounded (hf.time D.length)).congr
    fun _ hz => letter_time D.toFramed hf.smooth hz

theorem time_letterB (hf : ClassB 0 S f) : ClassB 0 S (letter D.toFramed 0 f) :=
  (ClassB.mul D.reciprocal_class (hf.time D.length)).congr
    fun _ hz => letter_time D.toFramed hf.bounded.smooth hz

/-- The normal derivative is in `𝒩` as soon as the time derivative is. -/
theorem time_letterN (hf : ClassB 0 S f) (ht : ClassN 0 S (timeDerivative 0 S f)) :
    ClassN 0 S (letter D.toFramed 0 f) :=
  (ClassN.mul D.reciprocal_class ht).congr
    fun _ hz => letter_time D.toFramed hf.bounded.smooth hz

theorem letterH (hf : ClassH 0 S f) (μ : Fin 4) : ClassH 0 S (letter D.toFramed μ f) := by
  induction μ using Fin.cases with
  | zero => exact D.time_letterH hf
  | succ i => exact D.space_letter (hf.toN D.length).toClassB i

theorem letterB (hf : ClassB 0 S f) (μ : Fin 4) : ClassB 0 S (letter D.toFramed μ f) := by
  induction μ using Fin.cases with
  | zero => exact D.time_letterB hf
  | succ i => exact ((D.space_letter hf i).toN D.length).toClassB

/-- Every word preserves `ℋ`. -/
theorem wordH (hf : ClassH 0 S f) (w : List (Fin 4)) : ClassH 0 S (word D.toFramed w f) := by
  induction w with
  | nil => exact hf
  | cons μ w ih => exact D.letterH ih μ

/-- Every word preserves `ℬ`, and a word with a spatial letter maps `ℬ` to `ℋ`. -/
theorem wordB (hf : ClassB 0 S f) (w : List (Fin 4)) : ClassB 0 S (word D.toFramed w f) ∧
    ((∃ i : Fin 3, i.succ ∈ w) → ClassH 0 S (word D.toFramed w f)) := by
  induction w with
  | nil => exact ⟨hf, fun ⟨i, hi⟩ => absurd hi List.not_mem_nil⟩
  | cons μ w ih =>
    refine ⟨D.letterB ih.1 μ, fun ⟨i, hi⟩ => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact D.space_letter ih.1 i
    · exact D.letterH (ih.2 ⟨i, hi⟩) μ

/-- The powers of T preserve `𝒩`. -/
theorem wordN (hf : ClassN 0 S f) (k : ℕ) :
    ClassN 0 S (word D.toFramed (List.replicate k 0) f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact D.time_letterN ih.toClassB (ih.time D.length)

/-- A nonempty power of T maps a field of `ℬ` with time derivative in `𝒩` to `𝒩`. -/
theorem word_rate (hf : ClassB 0 S f) (ht : ClassN 0 S (timeDerivative 0 S f)) (k : ℕ) :
    ClassN 0 S (word D.toFramed (List.replicate (k+1) 0) f) := by
  rw [List.replicate_succ', word_append]
  exact D.wordN (D.time_letterN hf ht) k

/-! ### The words on the geometric fields -/

/-- The derivative `∂_t n = -∂_t(1-n)` is in `𝒩`. -/
theorem lapse_rate_class : ClassN 0 S (timeDerivative 0 S D.n) := by
  refine (D.deviation_class.time D.length).neg.congr fun z hz => ?_
  have hd := time_derivative D.length D.smooth_n hz.1 z.2
  have h := (hd.const_sub 1).derivWithin (uniqueDiffOn_Icc D.length z.1 hz.1)
  exact neg_eq_iff_eq_neg.mp (h.symm)

theorem frame_rate_class (p i : Fin 3) :
    ClassN 0 S (timeDerivative 0 S fun z => (D.e i.succ z).2 p) :=
  (D.velocity_class.linear (matrixEntry p i)).congr fun _ hz =>
    time_component D.length (smooth_frame D.toFramed) (matrixEntry p i) hz

variable {P : Fin 3 → ChartPoint → Connection.Mat}

/-- The entries of a smooth potential are in `𝒩`. -/
theorem potential_entry (hP : IsPotential D.toFramed P)
    (cP : ∀ i, ∀ t ∈ Icc 0 S, Continuous fun x : X => P i (t,x)) (i : Fin 3) (α β : Fin 4) :
    ClassN 0 S fun z => P i z α β := by
  obtain ⟨-, Q, -, -, -, hu, hN, -⟩ := D.matrix_potential
  refine (ClassN.matrix_iff.mp (hN i) α β).congr fun z hz => ?_
  rw [hu P hP cP i hz]

theorem curl_class (hB : ∀ i α β, ClassN 0 S fun z => P i z α β) (i : Fin 3) (α β : Fin 4) :
    ClassH 0 S fun z => matrixCurl D.toFramed P i z α β :=
  ClassH.sum Finset.univ fun j _ => ClassH.sum Finset.univ fun l _ =>
    ClassH.mul (ClassC.const _) (D.space_letter (hB l α β).toClassB j)

/-- **Lemma** `st:fd180-8:words`. All words act on scalar entries. The potential is the smooth
representative of `matrix_potential`, or any solution with continuous slices. -/
theorem ordered_words (hP : IsPotential D.toFramed P)
    (cP : ∀ i, ∀ t ∈ Icc 0 S, Continuous fun x : X => P i (t,x)) :
    (∀ w : List (Fin 4),
      (∀ i : Fin 3, ∀ α β, ClassH 0 S (word D.toFramed w fun z => D.A i.succ z α β)) ∧
      ∀ i, ClassH 0 S (word D.toFramed w (D.R i))) ∧
    (∀ w : List (Fin 4), (∃ i : Fin 3, i.succ ∈ w) →
      ClassH 0 S (word D.toFramed w D.n) ∧
      ClassH 0 S (word D.toFramed w fun z => (D.n z)⁻¹) ∧
      (∀ p i, ClassH 0 S (word D.toFramed w fun z => frameArray D.toFramed z.1 z.2 p i)) ∧
      (∀ α β, ClassH 0 S (word D.toFramed w fun z => D.A 0 z α β)) ∧
      ∀ i α β, ClassH 0 S (word D.toFramed w fun z => P i z α β)) ∧
    (∀ k : ℕ, (∀ α β, ClassN 0 S (word D.toFramed (List.replicate k 0) fun z => D.A 0 z α β)) ∧
      ∀ i α β, ClassN 0 S (word D.toFramed (List.replicate k 0) fun z => P i z α β)) ∧
    (∀ k : ℕ, 1 ≤ k → ClassN 0 S (word D.toFramed (List.replicate k 0) D.n) ∧
      ClassN 0 S (word D.toFramed (List.replicate k 0) fun z => (D.n z)⁻¹) ∧
      ∀ p i, ClassN 0 S
        (word D.toFramed (List.replicate k 0) fun z => frameArray D.toFramed z.1 z.2 p i)) ∧
    ∀ i α β, ClassH 0 S (fun z => curlRemainder D.toFramed P i z α β) ∧
      ClassH 0 S (letter D.toFramed 0 fun z => curlRemainder D.toFramed P i z α β) := by
  have hB := D.potential_entry hP cP
  have hE (i : Fin 3) (α β : Fin 4) :
      ClassH 0 S fun z => curlRemainder D.toFramed P i z α β :=
    (D.connection_entry i α β).sub (D.curl_class hB i α β)
  refine ⟨fun w => ⟨fun i α β => D.wordH (D.connection_entry i α β) w, fun i =>
    D.wordH (D.curvature_entry i) w⟩, fun w hw => ⟨(D.wordB D.lapse_class w).2 hw,
      (D.wordB D.reciprocal_class w).2 hw, fun p i => (D.wordB (D.frame_entry p i) w).2 hw,
      fun α β => (D.wordB (D.temporal_entry α β).toClassB w).2 hw, fun i α β =>
        (D.wordB (hB i α β).toClassB w).2 hw⟩, fun k =>
      ⟨fun α β => D.wordN (D.temporal_entry α β) k, fun i α β => D.wordN (hB i α β) k⟩,
      fun k hk => ?_, fun i α β =>
        ⟨hE i α β, D.time_letterH (hE i α β)⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  exact ⟨D.word_rate D.lapse_class D.lapse_rate_class k,
    D.word_rate D.reciprocal_class D.reciprocal_rate_class k, fun p i =>
      D.word_rate (D.frame_entry p i) (D.frame_rate_class p i) k⟩

end JetData

end Curvature.LowReference
