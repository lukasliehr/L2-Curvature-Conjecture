import Curvature.Connection.Words.Products
import Curvature.Recovery.LapseWords

/-!
# Linearity of derivatives along words

The ordered composites of the directional derivatives along smooth fields are linear on smooth
functions. These formulas are used for `st:temporal-hierarchy:v-lemma` and its successors, where
finite sums of products are differentiated along a word.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (smoothAlgebra derivation)
open Connection.Words (word composite word_composite)

section Composite

variable {E H M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {e : ι → ∀ p : M, TangentSpace I p}
  (he : ∀ i, SmoothField I (e i)) (W : List ι)

include he

theorem composite_sum (s : Finset κ) {f : κ → M → ℝ} (hf : ∀ ν, SmoothScalar I (f ν)) (p : M) :
    composite I e W (fun q => ∑ ν ∈ s, f ν q) p = ∑ ν ∈ s, composite I e W (f ν) p := by
  let F (ν : κ) : smoothAlgebra I M := ⟨f ν,hf ν⟩
  have h₀ : (∑ ν ∈ s, F ν).1 = fun q => ∑ ν ∈ s, f ν q := funext fun q => by
    rw [← Connection.ev_apply,map_sum]
    rfl
  have hw (F : smoothAlgebra I M) : Connection.ev I p (word (fun i => derivation (he i)) W F) =
      composite I e W F.1 p := congrFun (word_composite he W F) p
  have h := congrArg (Connection.ev I p) (map_sum (word (fun i => derivation (he i)) W) F s)
  rw [hw,h₀,map_sum] at h
  exact h.trans (Finset.sum_congr rfl fun ν _ => hw (F ν))

theorem composite_add {f h : M → ℝ} (hf : SmoothScalar I f) (hh : SmoothScalar I h) (p : M) :
    composite I e W (fun q => f q + h q) p = composite I e W f p + composite I e W h p := by
  have := composite_sum he W Finset.univ (f := ![f,h]) (Fin.forall_fin_two.mpr ⟨hf,hh⟩) p
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using this

theorem composite_const_mul (c : ℝ) {f : M → ℝ} (hf : SmoothScalar I f) (p : M) :
    composite I e W (fun q => c * f q) p = c * composite I e W f p := by
  let F : smoothAlgebra I M := ⟨f,hf⟩
  have hw (F : smoothAlgebra I M) : Connection.ev I p (word (fun i => derivation (he i)) W F) =
      composite I e W F.1 p := congrFun (word_composite he W F) p
  have h := congrArg (Connection.ev I p) ((word (fun i => derivation (he i)) W).map_smul c F)
  rw [hw,map_smul,hw] at h
  exact h

theorem composite_neg {f : M → ℝ} (hf : SmoothScalar I f) (p : M) :
    composite I e W (fun q => -f q) p = -composite I e W f p := by
  have h := composite_const_mul he W (-1) hf p
  simpa only [neg_one_mul] using h

theorem composite_sub {f h : M → ℝ} (hf : SmoothScalar I f) (hh : SmoothScalar I h) (p : M) :
    composite I e W (fun q => f q - h q) p = composite I e W f p - composite I e W h p := by
  have := composite_add he W hf hh.neg p
  simpa only [← sub_eq_add_neg,composite_neg he W hh] using this

end Composite

/-! ### Spatial frame words -/

section Spatial

open Connection (Setting)
open Connection.Words (part)
open LapseWords (dW)

variable {E H M κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (W : List (Fin 3)) {f h : M → ℝ}

theorem dW_smooth (hf : SmoothScalar I f) : SmoothScalar I (dW C W f) :=
  Connection.Words.composite_smooth (e := fun i : Fin 3 => C.e i.succ) (fun i => C.smooth i.succ)
    W hf

theorem dW_sum (s : Finset κ) {f : κ → M → ℝ} (hf : ∀ ν, SmoothScalar I (f ν)) (p : M) :
    dW C W (fun q => ∑ ν ∈ s, f ν q) p = ∑ ν ∈ s, dW C W (f ν) p :=
  composite_sum (e := fun i : Fin 3 => C.e i.succ) (fun i => C.smooth i.succ) W s hf p

theorem dW_add (hf : SmoothScalar I f) (hh : SmoothScalar I h) (p : M) :
    dW C W (fun q => f q + h q) p = dW C W f p + dW C W h p :=
  composite_add (e := fun i : Fin 3 => C.e i.succ) (fun i => C.smooth i.succ) W hf hh p

theorem dW_sub (hf : SmoothScalar I f) (hh : SmoothScalar I h) (p : M) :
    dW C W (fun q => f q - h q) p = dW C W f p - dW C W h p :=
  composite_sub (e := fun i : Fin 3 => C.e i.succ) (fun i => C.smooth i.succ) W hf hh p

theorem dW_neg (hf : SmoothScalar I f) (p : M) : dW C W (fun q => -f q) p = -dW C W f p :=
  composite_neg (e := fun i : Fin 3 => C.e i.succ) (fun i => C.smooth i.succ) W hf p

theorem dW_const_mul (c : ℝ) (hf : SmoothScalar I f) (p : M) :
    dW C W (fun q => c * f q) p = c * dW C W f p :=
  composite_const_mul (e := fun i : Fin 3 => C.e i.succ) (fun i => C.smooth i.succ) W c hf p

/-- The product rule. Each factor receives the subword at its positions. -/
theorem dW_mul (hf : SmoothScalar I f) (hh : SmoothScalar I h) (p : M) :
    dW C W (fun q => f q * h q) p =
      ∑ σ : Fin W.length → Fin 2, dW C (part W σ 0) f p * dW C (part W σ 1) h p :=
  Connection.Words.ordered_product (e := fun i : Fin 3 => C.e i.succ) (fun i => C.smooth i.succ)
    W hf hh p

theorem dW_append (V : List (Fin 3)) (f : M → ℝ) : dW C (V ++ W) f = dW C V (dW C W f) :=
  Connection.Words.composite_append I (fun i : Fin 3 => C.e i.succ) V W f

end Spatial

end Curvature.Recovery
