import Curvature.Recovery.AtomData.Sums
import Curvature.Recovery.CapProducts.GraphNorms

/-!
# The scalar graph norms of the entries and the graph size

For Lemma `st:fd179-1:atoms`. The leaf norms `‖∇²φ‖₂ + ‖d(Tφ)‖₂ + ‖dφ‖₂` of the 48 entries
`φ = (d_W B)_l` are summed over all words `W` of the length `m`. The graph size consists of the
norms of the arrays of the entries above the diagonal. In `L²` the sum over the 48 entries of a word
costs the factor `√48`, and the full matrices with skew lowered entries cost the factor `√2`. Both
factors hold for every odd operator on the entries.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.AtomData

open CapProducts (graphSize hessianArray wordArray)
open Connection (Setting lower sign)
open DivCurl (arrayNorm arrayNorm_reindex)
open LapseWords (dW)
open ProductSlab (gradLen gradLen_continuous hessLen hessLen_continuous smooth_T)

section Operators

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {β : Type*} [Fintype β]
  {𝓓 : β → (M → ℝ) → M → ℝ}
  (h𝓓 : ∀ b f, SmoothScalar I f → 𝓓 b (fun p => -f p) = fun p => -𝓓 b f p)
  (B : Cartan.Potential I M)
include h𝓓

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- For an odd operator the length over all entries of the potential is `√2` times the length over
the entries above the diagonal. -/
theorem operated_potential (p : M) : arrayNorm (operated 𝓓 (matrices B.B) p) =
    √2 * arrayNorm (operated 𝓓 (upper B.B) p) := by
  refine (operated_raise (fun b i α β => h𝓓 b _ (B.smooth i α β)) p).symm.trans ?_
  exact operated_skew (V := fun i q => lower (B.B i q))
    (fun b i α β => h𝓓 b _ ((SmoothScalar.constant (sign α)).mul (B.smooth i α β)))
    (fun i q α β => B.skew i q α β) p

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- For an odd operator the sum over the 48 entries of the potential of the norms on a leaf is at
most `√96` times the norm of the array above the diagonal. -/
theorem entries_potential {N : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    {μ : Measure N} {j : N → M} (hj : Continuous j)
    (hc : ∀ l, Continuous fun p => arrayNorm fun b => 𝓓 b (fun q => matrices B.B q l) p) :
    ∑ l, eLpNorm (fun x => arrayNorm fun b => 𝓓 b (fun q => matrices B.B q l) (j x)) 2 μ ≤
      ENNReal.ofReal √96 * eLpNorm (fun x => arrayNorm (operated 𝓓 (upper B.B) (j x))) 2 μ := by
  have h := (array_entry_bounds (μ := μ) (p := 2)
    (U := fun x l => arrayNorm fun b => 𝓓 b (fun q => matrices B.B q l) (j x))
    fun l => ((hc l).comp hj).aestronglyMeasurable).2.2.2
  have he (x : N) : arrayNorm (fun l => arrayNorm fun b => 𝓓 b (fun q => matrices B.B q l) (j x)) =
      √2 * arrayNorm (operated 𝓓 (upper B.B) (j x)) :=
    (arrayNorm_split (operated 𝓓 (matrices B.B) (j x))).symm.trans (operated_potential h𝓓 B (j x))
  have hn : (Fintype.card (Fin 3 × Fin 4 × Fin 4) : ℝ) * 2 = 96 := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    norm_num
  refine h.trans_eq ?_
  rw [extended_scale (Real.sqrt_nonneg 2) he,← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (Nat.cast_nonneg _),hn]

end Operators

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ}

/-- The length of the covariant Hessian as the length of the array of its frame components. -/
theorem hessLen_array (f : M → ℝ) (p : M) : hessLen C f p =
    arrayNorm fun a : Fin 3 × Fin 3 => C.spatialHessian f a.1 a.2 p :=
  congrArg Real.sqrt
    (Fintype.sum_prod_type fun a : Fin 3 × Fin 3 => C.spatialHessian f a.1 a.2 p ^ 2).symm

/-- The leaf norms of the 48 entries of one word. -/
theorem word_sum (P : FramedProduct C 0 S Λ) (B : Cartan.Potential I M) (V : List (Fin 3))
    (s : P.J) : ∑ l, P.slab.entryLeaf (dW C V fun q => matrices B.B q l) s ≤
      ENNReal.ofReal √96 *
        (P.slab.leaves.slice 2 (hessianArray C (wordArray C V (upper B.B))) s +
          P.slab.leaves.slice 2 (grad C (time C (wordArray C V (upper B.B)))) s +
          P.slab.leaves.slice 2 (grad C (wordArray C V (upper B.B))) s) := by
  have hs (l : Fin 3 × Fin 4 × Fin 4) : SmoothScalar I (dW C V fun q => matrices B.B q l) :=
    dW_smooth C V (B.smooth l.1 l.2.1 l.2.2)
  have hj : Continuous (P.leaf s) := (P.slab.level s).smooth.continuous
  have hd (f : M → ℝ) (p : M) (i : Fin 3) : C.d (fun q => -f q) p i = -C.d f p i := by
    change mvfderiv I (fun q => -f q) p (C.e i.succ p) = _
    rw [mvfderiv_fun_neg]
    rfl
  have hT (f : M → ℝ) : C.T (fun q => -f q) = fun q => -C.T f q := funext fun p => by
    change mvfderiv I (fun q => -f q) p (C.e 0 p) = _
    rw [mvfderiv_fun_neg]
    rfl
  have hw {f : M → ℝ} (hf : SmoothScalar I f) : dW C V (fun q => -f q) = fun q => -dW C V f q :=
    funext (dW_neg C V hf)
  have h₁ := entries_potential (μ := P.slab.leaves.measure s)
    (𝓓 := fun (a : Fin 3 × Fin 3) f p => C.spatialHessian (dW C V f) a.1 a.2 p)
    (fun a f hf => funext fun p => by
      simp only [hw hf,Setting.spatialHessian,hd,mul_neg,Finset.sum_neg_distrib]
      ring) B hj
    fun l => (hessLen_continuous C (hs l)).congr fun p => hessLen_array _ p
  have h₂ := entries_potential (μ := P.slab.leaves.measure s)
    (𝓓 := fun (i : Fin 3) f p => C.d (C.T (dW C V f)) p i)
    (fun i f hf => funext fun p => by rw [hw hf,hT,hd]) B hj
    fun l => gradLen_continuous C (smooth_T C (hs l))
  have h₃ := entries_potential (μ := P.slab.leaves.measure s)
    (𝓓 := fun (i : Fin 3) f p => C.d (dW C V f) p i)
    (fun i f hf => funext fun p => by rw [hw hf,hd]) B hj
    fun l => gradLen_continuous C (hs l)
  have e₁ : P.slab.leaves.slice 2 (hessianArray C (wordArray C V (upper B.B))) s =
      eLpNorm (fun x => arrayNorm (operated
        (fun (a : Fin 3 × Fin 3) f p => C.spatialHessian (dW C V f) a.1 a.2 p)
          (upper B.B) (P.leaf s x))) 2 (P.slab.leaves.measure s) :=
    congrArg (eLpNorm · 2 (P.slab.leaves.measure s)) (funext fun x =>
      (arrayNorm_reindex (Equiv.prodAssoc (Fin 3) (Fin 3) _) _).symm)
  simp only [FramedSlab.entryLeaf,slice_single,Finset.sum_add_distrib,mul_add,hessLen_array,e₁]
  exact add_le_add (add_le_add h₁ h₂) h₃

/-- The leaf norms `‖∇²φ‖₂ + ‖d(Tφ)‖₂ + ‖dφ‖₂`, summed over all entries `φ` of `d^m B`, are at most
`√96` times the graph size of the order `m`. -/
theorem graph_sum (P : FramedProduct C 0 S Λ) (B : Cartan.Potential I M) (m : ℕ) (s : P.J) :
    ∑ a, P.slab.entryLeaf (fun q => jet C m (matrices B.B) q a) s ≤
      ENNReal.ofReal √96 * graphSize P B m s := by
  rw [Fintype.sum_prod_type,graphSize,Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have he (l : Fin 3 × Fin 4 × Fin 4) : (fun q => jet C m (matrices B.B) q (w,l)) =
      dW C (List.ofFn w) fun q => matrices B.B q l := funext fun q => jet_apply C m q w l
  simp only [he]
  exact word_sum P B (List.ofFn w) s

end Curvature.Recovery.AtomData
