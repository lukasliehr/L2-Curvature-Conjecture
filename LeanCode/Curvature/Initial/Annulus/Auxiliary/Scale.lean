import Curvature.Initial.Annulus.Auxiliary.Words
import Curvature.Initial.Annulus.Auxiliary.Result
import Curvature.Extension.Classical.Final.Dyadic.Scaling
import Curvature.Extension.Classical.Interior.Holder.Projection

/-!
# Rescaled derivative words on the transition shell

For Lemma 46.3(5), `st:initial-defects:aux`, commute all words into
the multi-index list before applying the annulus witness. Dilation
costs four per letter and one additional factor for the second field.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary
open Parabolic.Graph (Field Ambient)
open Parabolic.Graph.Coefficient (directional_post)
open Sobolev (axis directional coordinateDirections multiplicity)
open Weighted (JetIndex degree)
open Extension.Classical (Choices Setup Sym eSym matrixField entries entries_e Matrix3
  shellTransition classicalPartial)
open Extension.Classical.Interior.Holder (asMatrix)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ambient → F} {m : ℕ} {a : ℝ} {K : Set Ambient}

theorem order_le (l : List (Fin 3)) (hl : l.length ≤ m) :
    multiplicity l ∈ Sobolev.indices 3 m := by
  have he := (Sobolev.coordinateDirections_perm l).length_eq
  rw [List.length_map,Sobolev.coordinateDirections_length] at he
  exact Sobolev.mem_indices.mpr (he.symm.trans_le hl)

theorem word_eq (hf : ContDiff ℝ ∞ f) (l : List (Fin 3)) :
    directional (l.map axis) f = classicalPartial (multiplicity l) f := by
  have hs := (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl l.length)).contDiffOn
    (s := univ)
  exact funext fun x => Sobolev.directional_perm isOpen_univ hs (by simp)
    (Sobolev.coordinateDirections_perm l) (mem_univ x)

theorem partial_le (h : cNorm K m f ≤ ENNReal.ofReal a) (ha : 0 ≤ a)
    (α : JetIndex m) {x : Ambient} (hx : x ∈ K) : ‖classicalPartial α.val f x‖ ≤ a := by
  apply (ENNReal.ofReal_le_ofReal_iff ha).mp
  rw [ofReal_norm]
  exact (le_iSup₂_of_le x hx le_rfl).trans
    ((Finset.single_le_sum (f := fun β : JetIndex m => ⨆ z ∈ K, ‖classicalPartial β.val f z‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_univ α)).trans h)

theorem rescale (hf : ContDiff ℝ ∞ f) (h : cNorm K m f ≤ ENNReal.ofReal a) (ha : 0 ≤ a)
    (hm : ∀ x ∈ shell, (4:ℝ) • x ∈ K) :
    Bound m (fun x => f ((4:ℝ) • x)) (4^m*a) ∧
    Bound m (fun x => (4:ℝ) • f ((4:ℝ) • x)) (4^(m+1)*a) := by
  have hs : ContDiff ℝ ∞ (fun x => f ((4:ℝ) • x)) :=
    hf.comp (f := fun x : Ambient => (4:ℝ) • x) (by fun_prop)
  constructor
  · refine ⟨hs,by positivity,fun l hl x hx => ?_⟩
    rw [word_eq hs,Extension.Classical.Final.partial_rescale hf (by norm_num : (0:ℝ) < 4),
      norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Sobolev.mem_indices.mp (order_le l hl)))
      (partial_le h ha ⟨_,order_le l hl⟩ (hm x hx)) (norm_nonneg _) (by positivity)
  · refine ⟨hs.const_smul _,by positivity,fun l hl x hx => ?_⟩
    rw [word_eq (hs.const_smul _),Extension.Classical.Final.partial_rescale_smul hf
      (by norm_num : (0:ℝ) < 4),norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right
      (Sobolev.mem_indices.mp (order_le l hl)) 1))
      (partial_le h ha ⟨_,order_le l hl⟩ (hm x hx)) (norm_nonneg _) (by positivity)

theorem matrix_norm (v : Sym) : ‖asMatrix v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (frobenius_norm_sq _).trans (Extension.Classical.matrix_length_sq v.val).symm

theorem Bound.entries {u : Ambient → Sym} (h : Bound m u a) :
    Bound m (matrixField u) a := by
  refine ⟨Extension.Classical.Interior.matrix_smooth h.smooth,h.nonneg,fun l hl x hx => ?_⟩
  change ‖directional (l.map axis) (asMatrix ∘ u) x‖ ≤ _
  exact (congrArg (fun z : Matrix3 => ‖z‖)
    (congrFun (directional_post asMatrix h.smooth (l.map axis)) x)).trans_le
      ((matrix_norm _).trans_le (h.le _ hl x hx))

theorem Bound.cNorm_le (h : Bound m f a) :
    cNorm shell m f ≤ ENNReal.ofReal ((Fintype.card (JetIndex m):ℝ)*a) := by
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,← nsmul_eq_mul,
    ← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun α _ => iSup₂_le fun x hx => ?_
  have he := (Sobolev.coordinateDirections_perm (Mixed.word α.val)).length_eq
  rw [List.length_map,Mixed.multiplicity_word,Sobolev.coordinateDirections_length] at he
  rw [← ofReal_norm,classicalPartial,← Mixed.derivs_axis]
  exact ENNReal.ofReal_le_ofReal (h.le _ (he.trans_le (Sobolev.mem_indices.mp α.property)) x hx)

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

theorem cut_bound (p : Parameters S) (m : ℕ) :
    Bound m (CutoffInput.ξ p) (4^m*p.cut.size m) := by
  have he : cNorm univ m p.cut.χ = ENNReal.ofReal (p.cut.size m) :=
    (ENNReal.ofReal_toReal (p.cut.finite m).ne).symm
  exact (rescale p.cut.smooth he.le ENNReal.toReal_nonneg (fun _ _ => trivial)).1

theorem fields_bound (m : ℕ) :
    Bound m (fun x => D.h x - 1) (4^m*(p.W.Cm m*D.d.η.toReal)) ∧
    Bound m D.l (4^(m+1)*(p.W.Cm m*D.d.η.toReal)) := by
  have hs (x : Ambient) (hx : x ∈ shell) : (4:ℝ) • x ∈ shellTransition := by
    rcases hx with ⟨hl,hu⟩
    unfold shellTransition
    rw [mem_setOf_eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    constructor <;> linarith
  have ha := mul_nonneg (p.W.annular_pos m).le (ENNReal.toReal_nonneg (a := D.d.η))
  have hg := rescale (D.bounds.smooth.1.sub (contDiff_const (c := eSym)))
    (le_self_add.trans (D.bounds.annulus m)) ha hs
  have hk := rescale D.bounds.smooth.2 (le_add_self.trans (D.bounds.annulus m)) ha hs
  have he : (fun x => D.h x - 1) = matrixField (fun x => D.w.g ((4:ℝ) • x) - eSym) := by
    funext x
    change entries (D.w.g ((4:ℝ) • x)).val - 1 =
      entries ((D.w.g ((4:ℝ) • x)).val - Extension.Classical.e)
    rw [map_sub,entries_e]
  rw [he,D.l_eq]
  refine ⟨hg.1.entries,?_⟩
  have hh : Atoms.NormalizedWeights.scaleK 1 D.w.k =
      fun x => (4:ℝ) • D.w.k ((4:ℝ) • x) := by
    funext x
    rw [Atoms.NormalizedWeights.scaleK,mul_one]
  rw [hh]
  exact hk.2.entries

end Curvature.Initial.Annulus.Auxiliary
