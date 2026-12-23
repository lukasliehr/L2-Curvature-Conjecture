import Curvature.LowReference.ExportTransfer.Correspondence
import Curvature.Terminal.Bounds.Orders

/-!
# The ordered arrays of the terminal member

Step 3 of `st:a21-terminal-packet:actual`, the change of the orientation. The ordered derivatives
of `terminal:bounds` are the frame words of the recovery arrays with another order of the indices.
The arrays of the export and of its normalized member have the same lengths at corresponding points
and the leaf measures are the same. Hence the two sums of `terminal:bounds` are the same sums of
leaf norms on the normalized member.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.UnitBounds

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Cartan (Potential)
open Connection (Mat)
open DivCurl (arrayNorm arrayNorm_reindex)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Export (frameSign)
open LowReference.ExportTransfer (Matched Member Signed clockTime firstPoint secondPoint signedLeaf)
open LowReference.Selected (BufferNumbers SelectedProduct)
open Recovery (FramedProduct SmoothArray connectionField curl derived fields_smooth grad jet
  jetError jetError_smooth jet_apply matrices spatialField temporalField time wordError)
open Recovery.LapseWords (dW)
open Registration (UnitSlab)

local notation "A₄" => 𝓡∂ 4

/-! ### Words on matrices and on entries -/

section Words

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Connection.Setting I g t)

/-- A word in the spatial frame acts on every entry of a matrix. -/
theorem word_entry (W : List (Fin 3)) (U : M → Mat) (α β : Fin 4) (p : M) :
    Connection.word I (W.map fun i => C.e i.succ) U p α β = dW C W (fun q => U q α β) p := by
  induction W generalizing p with
  | nil => rfl
  | cons i W ih =>
    have h : (fun q => Connection.word I (W.map fun i => C.e i.succ) U q α β) =
        dW C W fun q => U q α β := funext ih
    exact congrArg (fun f => Connection.D I (C.e i.succ) f p) h

end Words

/-! ### The arrays of a unit slab -/

section Unit

universe u

variable (R : UnitSlab.{u} true) (p : ℕ) {ι : Type*} (F : ι → R.M → Mat)

theorem ordered_entry (w : Word p) (i : ι) (α β : Fin 4) (x : R.M) :
    Orders.ordered R p F (w,i) x α β = dW R.C (List.ofFn w) (fun q => F i q α β) x := by
  have h : Orders.directions R w = (List.ofFn w).map fun i => R.C.e i.succ := by
    rw [List.map_ofFn]
    rfl
  rw [Orders.ordered,h]
  exact word_entry R.C _ _ α β x

theorem ordered_array : matrices (Orders.ordered R p F) = fun x =>
    jet R.C p (matrices F) x ∘ Equiv.prodAssoc (Word p) ι (Fin 4 × Fin 4) := by
  funext x ⟨⟨w,i⟩,α,β⟩
  exact (ordered_entry R p F w i α β x).trans
    (jet_apply (U := matrices F) R.C p x w (i,α,β)).symm

/-- `E_p` is the array of the remainders of all words of length p. -/
theorem error_array : matrices (Orders.error R p) = fun x =>
    jetError R.C R.potential.B p x ∘ Equiv.prodAssoc (Word p) (Fin 3) (Fin 4 × Fin 4) := by
  funext x ⟨⟨w,i⟩,α,β⟩
  change Orders.error R p (w,i) x α β = wordError R.C R.potential.B (List.ofFn w) x (i,α,β)
  rw [Orders.error,Matrix.sub_apply,ordered_entry,Matrix.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => congrArg (WeylArray.epsilon i m l * ·) ?_
  exact congrArg (fun f => Connection.D A₄ (R.C.e m.succ) f x)
    (funext fun q => ordered_entry R p R.potential.B w l α β q)

variable [Fintype ι]

/-- The norms of matrix arrays on the leaves for an array with the same lengths. -/
theorem size_eq_slice {κ : Type*} [Fintype κ] {U : R.M → κ → ℝ}
    (h : ∀ x, arrayNorm (matrices F x) = arrayNorm (U x)) (s : R.J) (q : ℝ≥0∞) :
    haveI := R.carrier_nonempty
    R.arraySize F s q = R.cartan.framed.leaves.slice q U s := by
  haveI := R.carrier_nonempty
  refine congrArg (fun f : R.Slice s → ℝ => eLpNorm f q (R.μ s)) (funext fun x => ?_)
  refine Eq.trans ?_ (h x.val)
  change √(∑ i, ∑ j, ∑ k, F i x.val j k ^ 2) = √(∑ a, matrices F x.val a ^ 2)
  simp only [Fintype.sum_prod_type]
  rfl

theorem ordered_length (x : R.M) : arrayNorm (matrices (Orders.ordered R p F) x) =
    arrayNorm (jet R.C p (matrices F) x) := by
  rw [ordered_array]
  exact arrayNorm_reindex _ _

omit [Fintype ι] in
theorem error_grad_length (x : R.M) : arrayNorm (matrices (R.d (Orders.error R p)) x) =
    arrayNorm (grad R.C (jetError R.C R.potential.B p) x) := by
  have h : matrices (R.d (Orders.error R p)) x =
      grad R.C (matrices (Orders.error R p)) x ∘
        Equiv.prodAssoc (Fin 3) (Word p × Fin 3) (Fin 4 × Fin 4) := rfl
  rw [h,arrayNorm_reindex,error_array]
  exact arrayNorm_reindex ((Equiv.refl (Fin 3)).prodCongr
    (Equiv.prodAssoc (Word p) (Fin 3) (Fin 4 × Fin 4)))
    (grad R.C (jetError R.C R.potential.B p) x)

omit [Fintype ι] in
theorem error_time_length (x : R.M) : arrayNorm (matrices (R.dt (Orders.error R p)) x) =
    arrayNorm (time R.C (jetError R.C R.potential.B p) x) := by
  have h : matrices (R.dt (Orders.error R p)) x =
      time R.C (matrices (Orders.error R p)) x := rfl
  rw [h,error_array]
  exact arrayNorm_reindex (Equiv.prodAssoc (Word p) (Fin 3) (Fin 4 × Fin 4))
    (time R.C (jetError R.C R.potential.B p) x)

end Unit

/-! ### The remainders of all orders at corresponding points -/

section Matched

variable {E₀ H₀ M₀ E H M Z : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {g : BilinearField I M} {t : M → ℝ} {C₀ : Connection.Setting I₀ g₀ t₀}
  {C : Connection.Setting I g t} {F₀ : Z → M₀} {F : Z → M} {s : Fin 4 → ℝ}
  {B₀ : Potential I₀ M₀} {B : Potential I M}

/-- The remainders `E_W = d_W A - curl(d_W B)` of all words of length p. -/
theorem matched_error (h : Matched C₀ C F₀ F s)
    (hB : ∀ l z α β, B.B l (F z) α β = s α * s β * B₀.B l (F₀ z) α β) (p : ℕ) :
    Signed F₀ F (fun a : Word p × Fin 3 × Fin 4 × Fin 4 => s a.2.2.1 * s a.2.2.2)
      (jetError C₀ B₀.B p) (jetError C B.B p) := by
  have hf := h.fields.1
  refine ⟨fun a => hf.square a.2,fun z a => ?_⟩
  let W := List.ofFn a.1
  have h₁ := (h.word_array (fields_smooth C₀).1 (fields_smooth C).1 hf W).value z a.2
  have hp := h.potential hB
  have hd (l : Fin 3) (z : Z) (α β : Fin 4) : (derived C B W).B l (F z) α β =
      s α * s β * (derived C₀ B₀ W).B l (F₀ z) α β :=
    (h.word_array (U₀ := matrices B₀.B) (U := matrices B.B)
      (fun a => B₀.smooth a.1 a.2.1 a.2.2) (fun a => B.smooth a.1 a.2.1 a.2.2) hp W).value z
      (l,α,β)
  have h₂ := (h.curl hd).value z a.2
  change dW C W (fun q => spatialField C q a.2) (F z) -
      curl C (matrices (derived C B W).B) (F z) a.2 = s a.2.2.1 * s a.2.2.2 *
        (dW C₀ W (fun q => spatialField C₀ q a.2) (F₀ z) -
          curl C₀ (matrices (derived C₀ B₀ W).B) (F₀ z) a.2)
  rw [h₂,mul_sub]
  exact congrArg (· - _) h₁

end Matched

/-! ### The two sums on the normalized member -/

section Transfer

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {Q : InputChoices p} {N : BufferNumbers} {D : PreparedInput Q} {R : SelectedProduct.{u} N D 1}
  {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  {C₀ : Connection.Setting I₀ g₀ t₀} {P : FramedProduct C₀ 0 1 2} {B₀ : Potential I₀ M₀}

/-- The norm of an array on a leaf of the terminal export is the norm on the leaf of the member at
the time `qτ`. -/
theorem size_transfer (h : Member R P B₀) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : ι → (R.exported true).M → Mat} {U : (R.exported true).M → κ → ℝ} {U₀ : M₀ → κ → ℝ}
    {ε : κ → ℝ} (hF : ∀ x, arrayNorm (matrices F x) = arrayNorm (U x))
    (r : Signed (firstPoint P.leaf (clockTime true)) (secondPoint (signedLeaf R true)) ε U₀ U)
    (τ : (R.exported true).J) (q : ℝ≥0∞) :
    (R.exported true).arraySize F τ q = P.slab.leaves.slice q U₀ (clockTime true τ) := by
  haveI := (R.exported true).carrier_nonempty
  exact (size_eq_slice (R.exported true) F hF τ q).trans
    ((h.sameLeaves true (R.exported true).cartan.framed).slice r q τ)

/-- The first sum of `terminal:bounds` without the spectral cost. -/
theorem primary_transfer (h : Member R P B₀) (n : ℕ) : Orders.primary (R.exported true) n ≤
    ⨆ s : P.J, P.slab.leaves.slice 6 (jet C₀ n (connectionField C₀)) s +
      P.slab.leaves.slice 2 (jet C₀ (n + 1) (connectionField C₀)) s +
      P.slab.leaves.slice 2 (jet C₀ n (time C₀ (spatialField C₀))) s := by
  have H := h.matched true
  have h₀ := fields_smooth C₀
  have h₁ := fields_smooth (R.exportSetting true)
  refine iSup_le fun τ => le_trans (le_of_eq ?_) (le_iSup _ (clockTime true τ))
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact size_transfer h (fun x => ordered_length _ n _ x)
      (H.jet h₀.2.2.1 h₁.2.2.1 H.fields.2.2.1 n) τ 6
  · exact size_transfer h (fun x => ordered_length _ (n + 1) _ x)
      (H.jet h₀.2.2.1 h₁.2.2.1 H.fields.2.2.1 (n + 1)) τ 2
  · exact size_transfer h (fun x => ordered_length _ n _ x)
      (H.jet h₀.1.time h₁.1.time (H.time h₀.1 h₁.1 H.fields.1) n) τ 2

/-- The second sum of `terminal:bounds`. -/
theorem secondary_transfer (h : Member R P B₀) (n : ℕ) : Orders.secondary (R.exported true) n ≤
    ⨆ s : P.J, P.slab.leaves.slice 3 (grad C₀ (jetError C₀ B₀.B n)) s +
      P.slab.leaves.slice 3 (time C₀ (jetError C₀ B₀.B n)) s +
      P.slab.leaves.slice 3 (jet C₀ (n + 1) (temporalField C₀)) s +
      P.slab.leaves.slice 6 (jet C₀ (n - 1) (time C₀ (spatialField C₀))) s := by
  have H := h.matched true
  have h₀ := fields_smooth C₀
  have h₁ := fields_smooth (R.exportSetting true)
  have e := matched_error (B := (R.exported true).potential) H (h.potential_sign true) n
  have e₀ := jetError_smooth C₀ B₀.smooth n
  have e₁ := jetError_smooth (R.exportSetting true) (R.exported true).potential.smooth n
  refine iSup_le fun τ => le_trans (le_of_eq ?_) (le_iSup _ (clockTime true τ))
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact size_transfer h (fun x => error_grad_length _ n x) (H.grad e₀ e₁ e) τ 3
  · exact size_transfer h (fun x => error_time_length _ n x) (H.time e₀ e₁ e) τ 3
  · exact size_transfer h (fun x => ordered_length _ (n + 1) _ x)
      (H.jet h₀.2.1 h₁.2.1 H.fields.2.1 (n + 1)) τ 3
  · exact size_transfer h (fun x => ordered_length _ (n - 1) _ x)
      (H.jet h₀.1.time h₁.1.time (H.time h₀.1 h₁.1 H.fields.1) (n - 1)) τ 6

end Transfer

end Curvature.Terminal.UnitBounds
