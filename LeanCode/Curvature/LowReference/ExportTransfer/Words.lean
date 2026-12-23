import Curvature.LowReference.ExportTransfer.Correspondence

/-!
# The connection and the ordered words in the two clocks

The last statements of `st:fd180-7:cartan`. In the forward labels the connection matrices of the
export are `A_μ^q = s_μ Q A_μ Q`, for the forward product itself and for its normalized member. At
corresponding points all ordered spatial words of `A, A₀, B, E_j, TA` and their first normal
derivatives have the same array lengths, for each entry, for each single word and for the array of
all words of a fixed order. This holds for the components `E_j` of `A - curl B` and also for the
arrays `E_j` of the remainders `d_W A - curl (d_W B)` with `|W| = j`.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.ExportTransfer

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Cartan (Potential)
open Connection (Setting)
open Connection.Words (composite_smooth)
open DivCurl (arrayNorm)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Export (connection_sign flip flip_entry frameSign)
open LowReference.Selected
open Recovery
open Recovery.LapseWords (dW)
open Registration.UnitTime (domain)
open Terminal (InputChoices PreparedInput)

universe u

/-- Entries which agree up to a fixed sign have the same modulus. -/
theorem Signed.entry {Z M₀ M κ : Type*} {F₀ : Z → M₀} {F : Z → M} {ε : κ → ℝ} {U₀ : M₀ → κ → ℝ}
    {U : M → κ → ℝ} (h : Signed F₀ F ε U₀ U) (z : Z) (b : κ) : |U (F z) b| = |U₀ (F₀ z) b| := by
  have hs : |ε b| = 1 := by
    have h₁ := congrArg abs (h.square b)
    rw [abs_mul,abs_one] at h₁
    nlinarith [abs_nonneg (ε b)]
  rw [h.value,abs_mul,hs,one_mul]

/-! ### Words at two points -/

section Words

variable {E₀ H₀ M₀ E H M Z κ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {g : BilinearField I M} {t : M → ℝ} [Fintype κ]

/-- At the points `p₀` and `p` the ordered spatial words of the arrays `U₀` and `U` and their first
normal derivatives have the same array lengths. -/
structure SameWords (C₀ : Setting I₀ g₀ t₀) (C : Setting I g t) (p₀ : M₀) (p : M)
    (U₀ : M₀ → κ → ℝ) (U : M → κ → ℝ) : Prop where
  /-- each entry of each word and of its normal derivative -/
  entry : ∀ (W : List (Fin 3)) (b : κ),
    |dW C W (fun q => U q b) p| = |dW C₀ W (fun q => U₀ q b) p₀| ∧
    |C.T (dW C W fun q => U q b) p| = |C₀.T (dW C₀ W fun q => U₀ q b) p₀|
  /-- each word `e_{i₁} ⋯ e_{i_r}` -/
  word : ∀ W : List (Fin 3), arrayNorm (fun b => dW C W (fun q => U q b) p) =
    arrayNorm fun b => dW C₀ W (fun q => U₀ q b) p₀
  /-- the normal derivative of each word -/
  normal : ∀ W : List (Fin 3), arrayNorm (time C (fun q b => dW C W (fun q => U q b) q) p) =
    arrayNorm (time C₀ (fun q b => dW C₀ W (fun q => U₀ q b) q) p₀)
  /-- the array of all words of the order r -/
  jet : ∀ r : ℕ, arrayNorm (jet C r U p) = arrayNorm (jet C₀ r U₀ p₀)
  /-- the normal derivative of the array of all words of the order r -/
  time : ∀ r : ℕ, arrayNorm (time C (Recovery.jet C r U) p) =
    arrayNorm (time C₀ (Recovery.jet C₀ r U₀) p₀)

namespace Matched

variable {C₀ : Setting I₀ g₀ t₀} {C : Setting I g t} {F₀ : Z → M₀} {F : Z → M} {s : Fin 4 → ℝ}
  (h : Matched C₀ C F₀ F s)
include h

/-- Arrays which agree up to fixed signs have words of the same lengths. -/
theorem sameWords {ε : κ → ℝ} {U₀ : M₀ → κ → ℝ} {U : M → κ → ℝ} (h₀ : SmoothArray I₀ U₀)
    (h₁ : SmoothArray I U) (r : Signed F₀ F ε U₀ U) (z : Z) :
    SameWords C₀ C (F₀ z) (F z) U₀ U := by
  have k₀ (W : List (Fin 3)) : SmoothArray I₀ (fun q b => dW C₀ W (fun q => U₀ q b) q) := fun b =>
    composite_smooth (fun i => C₀.smooth i.succ) W (h₀ b)
  have k₁ (W : List (Fin 3)) : SmoothArray I (fun q b => dW C W (fun q => U q b) q) := fun b =>
    composite_smooth (fun i => C.smooth i.succ) W (h₁ b)
  constructor
  · exact fun W b => ⟨(h.word_array h₀ h₁ r W).entry z b,
      (h.time (k₀ W) (k₁ W) (h.word_array h₀ h₁ r W)).entry z b⟩
  · exact fun W => (h.word_array h₀ h₁ r W).length z
  · exact fun W => (h.time (k₀ W) (k₁ W) (h.word_array h₀ h₁ r W)).length z
  · exact fun n => (h.jet h₀ h₁ r n).length z
  · exact fun n => (h.time (h₀.jet n) (h₁.jet n) (h.jet h₀ h₁ r n)).length z

section Fields

variable {B₀ : Potential I₀ M₀} {B : Potential I M}
  (hB : ∀ l z α β, B.B l (F z) α β = s α * s β * B₀.B l (F₀ z) α β)
include hB

/-- The remainders `d_W A - curl (d_W B)` for the words of the length j. -/
theorem error_words (j : ℕ) :
    Signed F₀ F (fun a : (Fin j → Fin 3) × Fin 3 × Fin 4 × Fin 4 => s a.2.2.1 * s a.2.2.2)
      (jetError C₀ B₀.B j) (jetError C B.B j) := by
  have k₀ : SmoothArray I₀ (matrices B₀.B) := fun a => B₀.smooth a.1 a.2.1 a.2.2
  have k₁ : SmoothArray I (matrices B.B) := fun a => B.smooth a.1 a.2.1 a.2.2
  refine ⟨fun a => (h.potential hB).square a.2,fun z a => ?_⟩
  have h₁ := (h.word_array (fields_smooth C₀).1 (fields_smooth C).1 h.fields.1
    (List.ofFn a.1)).value z a.2
  have hd := h.word_array k₀ k₁ (h.potential hB) (List.ofFn a.1)
  have h₂ := (h.curl (B₀ := derived C₀ B₀ (List.ofFn a.1)) (B := derived C B (List.ofFn a.1))
    fun l z α β => hd.value z (l,α,β)).value z a.2
  exact (congrArg₂ (· - ·) h₁ h₂).trans (mul_sub _ _ _).symm

/-- The words of `A`, `A₀`, `B`, `E_j`, `TA` and `TA₀`. -/
theorem field_words (z : Z) :
    SameWords C₀ C (F₀ z) (F z) (spatialField C₀) (spatialField C) ∧
    SameWords C₀ C (F₀ z) (F z) (temporalField C₀) (temporalField C) ∧
    SameWords C₀ C (F₀ z) (F z) (matrices B₀.B) (matrices B.B) ∧
    SameWords C₀ C (F₀ z) (F z) (curlError C₀ B₀.B) (curlError C B.B) ∧
    SameWords C₀ C (F₀ z) (F z) (Recovery.time C₀ (spatialField C₀))
      (Recovery.time C (spatialField C)) ∧
    SameWords C₀ C (F₀ z) (F z) (Recovery.time C₀ (temporalField C₀))
      (Recovery.time C (temporalField C)) ∧
    ∀ j, SameWords C₀ C (F₀ z) (F z) (jetError C₀ B₀.B j) (jetError C B.B j) := by
  have a₀ := fields_smooth C₀
  have a₁ := fields_smooth C
  have k₀ : SmoothArray I₀ (matrices B₀.B) := fun a => B₀.smooth a.1 a.2.1 a.2.2
  have k₁ : SmoothArray I (matrices B.B) := fun a => B.smooth a.1 a.2.1 a.2.2
  refine ⟨h.sameWords a₀.1 a₁.1 h.fields.1 z,h.sameWords a₀.2.1 a₁.2.1 h.fields.2.1 z,
    h.sameWords k₀ k₁ (h.potential hB) z,h.sameWords (curlError_smooth C₀ B₀.smooth)
      (curlError_smooth C B.smooth) (h.error hB) z,?_,?_,fun j => ?_⟩
  · exact h.sameWords a₀.1.time a₁.1.time (h.time a₀.1 a₁.1 h.fields.1) z
  · exact h.sameWords a₀.2.1.time a₁.2.1.time (h.time a₀.2.1 a₁.2.1 h.fields.2.1) z
  · exact h.sameWords (jetError_smooth C₀ B₀.smooth j) (jetError_smooth C B.smooth j)
      (h.error_words hB j) z

end Fields

end Matched

end Words

/-! ### The export -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {Q : InputChoices p} {N : BufferNumbers} {D₁ : PreparedInput Q}

/-- `A_μ^q = s_μ Q A_μ Q` for the forward product and its export at every point, the caps
included. -/
theorem export_connection (R : SelectedProduct.{u} N D₁ 1) (b : Bool) (μ : Fin 4) (q : R.M) :
    (R.exported b).C.A μ q = frameSign b μ • (flip b * R.slab.setting.A μ q * flip b) := by
  ext α β
  rw [Matrix.smul_apply,flip_entry,smul_eq_mul]
  refine (connection_sign (R.exportSetting_frame b) μ q α β).trans ?_
  rw [mul_assoc (frameSign b μ),mul_assoc (frameSign b μ)]
  rfl

variable {R : SelectedProduct.{u} N D₁ 1}
  {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  {C₀ : Setting I₀ g₀ t₀} {P : FramedProduct C₀ 0 1 2} {B₀ : Potential I₀ M₀}

namespace Member

variable (h : Member R P B₀) (b : Bool) (τ : domain b) (x : X)
include h

/-- `A_μ^q = s_μ Q A_μ Q` for the normalized member and the export at corresponding points. -/
theorem export_connection (μ : Fin 4) : (R.exported b).C.A μ (signedLeaf R b τ x) =
    frameSign b μ • (flip b * C₀.A μ (P.leaf (clockTime b τ) x) * flip b) := by
  ext α β
  rw [Matrix.smul_apply,flip_entry,smul_eq_mul]
  refine ((h.matched b).connection μ (τ,x) α β).trans ?_
  change _ * C₀.A μ (P.leaf (clockTime b τ) x) α β = _
  ring

/-- At corresponding points in the two clocks all ordered spatial words of `A`, `A₀`, `B`, `E_j` and
`TA` and their first normal derivatives have the same array lengths. The components of
`A - curl B` and the arrays of `d_W A - curl (d_W B)` with `|W| = j` are both included. -/
theorem word_lengths :
    let C := (R.exported b).C
    let B := (R.exported b).potential
    let p₀ := P.leaf (clockTime b τ) x
    let p := signedLeaf R b τ x
    SameWords C₀ C p₀ p (spatialField C₀) (spatialField C) ∧
    SameWords C₀ C p₀ p (temporalField C₀) (temporalField C) ∧
    SameWords C₀ C p₀ p (matrices B₀.B) (matrices B.B) ∧
    SameWords C₀ C p₀ p (curlError C₀ B₀.B) (curlError C B.B) ∧
    SameWords C₀ C p₀ p (time C₀ (spatialField C₀)) (time C (spatialField C)) ∧
    SameWords C₀ C p₀ p (time C₀ (temporalField C₀)) (time C (temporalField C)) ∧
    ∀ j, SameWords C₀ C p₀ p (jetError C₀ B₀.B j) (jetError C B.B j) :=
  (h.matched b).field_words (h.potential_sign b) (τ,x)

end Member

end Curvature.LowReference.ExportTransfer
