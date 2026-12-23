import Curvature.Connection.Classes.TemporalBound
import Curvature.ProductSlab.Hessians.Smooth
import Curvature.ProductSlab.Sources.MixedRules
import Curvature.Recovery.Entry.Basic

/-!
# The signed source of the temporal connection on a product

For `st:fd158-1:spatial`. The lists of `st:connection:A0`(c) are evaluated on the manifold of
`st:connection:setting`. In product coordinates its three lengths are `|(A,a)|`, `|(dA,TA,dA₀)|` and
`|(A,A₀)|` over the independent lowered pairs, so `|ΔA₀| ≤ 12960 |X| (|D| + |X| |𝒜|)`. The identity
`a_i = -(A₀)_{0i}` gives `|X| ≤ |𝒜|` and `|dX| ≤ |D|`.
-/

open Module Set
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse.Framed

open Bel (ChartPoint)
open Connection (lower matrix pairSq sign)
open DivCurl (arrayNorm arrayNorm_reindex)
open Harmonic (X laplacian)
open NormalizedPhase.Interval
open ProductSlab.ProductSource (arrayNorm_prod hessians slope)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {s : ℝ} (B : Framed s) {z : ChartPoint} {t : ℝ}

theorem pairSq_pairs (U : Connection.Mat) : pairSq U = ∑ a : Pair, lower U a.val.1 a.val.2 ^ 2 :=
  Finset.sum_subtype _ (fun x => by simp) _

section Lengths

/-- The array `A₀` is a part of `(A,A₀)`. -/
theorem temporal_le_AA (z : ChartPoint) : len B.pairs₀ z ≤ len B.AA z :=
  arrayNorm_injective (φ := Sum.inr) Sum.inr_injective fun a => B.AA a z

/-- The array `dA₀` is a part of `D`. -/
theorem d_temporal_le_D (z : ChartPoint) : len (B.d B.pairs₀) z ≤ len B.D z :=
  arrayNorm_injective (φ := fun a : Fin 3 × Pair => Sum.inr (Sum.inr (Sum.inr a)))
    (fun _ _ h => Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))) fun a => B.D a z

/-- The entries of `da` are entries of `dA₀` up to the sign, so `|d(A,a)| ≤ |D|`. -/
theorem d_X_le (hz : z ∈ slab s) : len (B.d B.X) z ≤ len B.D z := by
  let φ : Fin 3 × ((Fin 3 × Pair) ⊕ Fin 3) → (Fin 4 × Fin 4 × Fin 4 × Fin 4) ⊕
      ((Fin 3 × (Fin 3 × Pair)) ⊕ ((Fin 3 × Pair) ⊕ (Fin 3 × Pair)))
    | (i,.inl a) => .inr (.inl (i,a))
    | (i,.inr j) => .inr (.inr (.inr (i,⟨(0,j.succ),j.succ_pos⟩)))
  have hφ : Function.Injective φ := by
    rintro ⟨i,a | j⟩ ⟨i',a' | j'⟩ h
    · simp only [φ,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
      rw [h.1,h.2]
    · simp [φ] at h
    · simp [φ] at h
    · simp only [φ,Sum.inr.injEq,Prod.mk.injEq,Subtype.mk.injEq,Fin.succ_inj,true_and] at h
      rw [h.1,h.2]
  refine le_of_eq_of_le ?_ (arrayNorm_injective hφ fun a => B.D a z)
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun p _ => ?_)
  obtain ⟨i,a | j⟩ := p
  · rfl
  · change B.ds (B.a j) i z ^ 2 = B.ds (B.pairs₀ ⟨(0,j.succ),j.succ_pos⟩) i z ^ 2
    rw [B.ds_congr hz (fun y hy => B.a_pair hy j) i,B.ds_neg (B.pairs₀_smooth _) hz,neg_sq]

end Lengths

section Setting

variable {B} {hm : B.Maximal} (q : B.times × Angular.Space)

theorem setting_potLength : (setting hm).potLength q = len B.X (incl q) := by
  refine congrArg Real.sqrt ?_
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [pairSq_pairs,setting_A]
    rfl
  · rw [setting_a]
    rfl

theorem setting_connLength : (setting hm).connLength q = len B.AA (incl q) := by
  refine congrArg Real.sqrt ?_
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · rw [pairSq_pairs,setting_A]
    rfl
  · rw [pairSq_pairs,setting_A]
    rfl

/-- The lowered entries of the frame derivatives of the connection matrices. -/
theorem setting_lower_D (μ ν α β : Fin 4) :
    lower (matrix (Connection.D NormalizedPhase.Interval.model ((setting hm).e μ))
      ((setting hm).A ν) q) α β =
        fderivWithin ℝ (B.conn ν α β) (slab s) (incl q) (B.e μ (incl q)) := by
  change sign α * Connection.D _ ((setting hm).e μ) (fun p => (setting hm).A ν p α β) q = _
  rw [show (fun p => (setting hm).A ν p α β) = (fun z => B.A ν z α β) ∘ incl from
    funext fun p => congrArg (fun M : Connection.Mat => M α β) (setting_A ν p),
    setting_D (B.A_smooth ν α β)]
  have hz := incl_slab q
  have h := fderivWithin_const_mul (B.unique _ hz)
    ((B.A_smooth ν α β).differentiableOn (by simp) _ hz) (sign α)
  exact (congrArg (fun L : ChartPoint →L[ℝ] ℝ => L (B.e μ (incl q))) h).symm

theorem setting_derLength_le : (setting hm).derLength q ≤ len B.D (incl q) := by
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  rw [← add_assoc]
  refine le_of_eq (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairSq_pairs]
    exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (setting_lower_D q l.succ i.succ _ _)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairSq_pairs]
    refine Finset.sum_congr rfl fun a _ => congrArg (· ^ 2)
      ((setting_lower_D q 0 i.succ _ _).trans ?_)
    rw [B.e_zero (incl_slab q)]
    rfl
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pairSq_pairs]
    exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (setting_lower_D q l.succ 0 _ _)

/-- The lowered entries of `ΔA₀`. -/
theorem setting_lower_lap (α β : Fin 4) : lower (matrix (setting hm).lap ((setting hm).A 0) q) α β =
    B.lap (B.conn 0 α β) (incl q) := by
  change sign α * (setting hm).lap (fun p => (setting hm).A 0 p α β) q = _
  rw [show (fun p => (setting hm).A 0 p α β) = (fun z => B.A 0 z α β) ∘ incl from
    funext fun p => congrArg (fun M : Connection.Mat => M α β) (setting_A 0 p),
    setting_lap (B.A_smooth 0 α β)]
  have hz := incl_slab q
  have hf := B.A_smooth 0 α β
  rw [lap,lap,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h₁ {y : ChartPoint} (hy : y ∈ slab s) : B.ds (B.conn 0 α β) l y =
      sign α * B.ds (fun z => B.A 0 z α β) l y := B.ds_const_mul hf hy (sign α) l
  rw [B.ds_congr hz (fun y hy => h₁ hy) l,B.ds_const_mul (B.ds_smooth hf l) hz,h₁ hz]
  ring

end Setting

/-- The bound of `st:connection:A0`(c) on a product. -/
theorem temporal_laplacian_le (hm : B.Maximal) (hv : B.Vacuum) (hc : B.Coulomb)
    (hz : z ∈ slab s) : len (fun a : Pair => B.lap (B.pairs₀ a)) z ≤
      12960 * len B.X z * (len B.D z + len B.X z * len B.AA z) := by
  obtain ⟨L,-,-,h⟩ := Connection.temporal_connection.{0,0,0}
  have h₁ := (h (setting hm) (setting_vacuum (hm := hm) hv)
    ((setting_coulomb (hm := hm)).mpr hc)).2.2 (B.over z)
  have h₂ : len (fun a : Pair => B.lap (B.pairs₀ a)) z =
      √(pairSq (matrix (setting hm).lap ((setting hm).A 0) (B.over z))) := by
    refine congrArg Real.sqrt ((pairSq_pairs _).trans (Finset.sum_congr rfl fun a _ => ?_)).symm
    rw [setting_lower_lap,B.incl_over hz]
    rfl
  rw [setting_potLength,setting_connLength,B.incl_over hz] at h₁
  rw [h₂]
  refine h₁.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _)
    (mul_nonneg (by norm_num) (len_nonneg _ _)))
  exact (setting_derLength_le _).trans_eq (by rw [B.incl_over hz])

section Leaf

variable {ι : Type*} [Fintype ι] {W : ι → ChartPoint → ℝ}

/-- The length `|dW|` on a leaf is the length of the array `(e_i W)`. -/
theorem slope_len (hW : ∀ i, ContDiffOn ℝ ∞ (W i) (slab s)) (ht : t ∈ Icc 0 s) (x : X) :
    slope (B.leaf_riemannian ht) (fun i y => W i (t,y)) x = len (B.d W) (t,x) := by
  refine (congrArg arrayNorm (funext fun i => B.differential_len (hW i) ht x)).trans ?_
  refine (arrayNorm_prod fun p : ι × Fin 3 => B.ds (W p.1) p.2 (t,x)).symm.trans ?_
  exact arrayNorm_reindex (Equiv.prodComm ι (Fin 3)) fun p => B.d W p (t,x)

/-- The length of all ordered second frame derivatives on a leaf. -/
theorem ordered_second_len (hW : ∀ i, ContDiffOn ℝ ∞ (W i) (slab s)) (ht : t ∈ Icc 0 s) (x : X) :
    hessians (B.leafBasis ht) (fun i y => W i (t,y)) x = len (B.d (B.d W)) (t,x) := by
  have h (p : ι × Fin 3 × Fin 3) : LeafHessian.along (B.leafBasis ht) p.2.1
      (LeafHessian.along (B.leafBasis ht) p.2.2 fun y => W p.1 (t,y)) x =
        B.ds (B.ds (W p.1) p.2.2) p.2.1 (t,x) := by
    rw [B.leafBasis_along ht (hW p.1),B.leafBasis_along ht (B.ds_smooth (hW p.1) _)]
  refine (congrArg arrayNorm (funext h)).trans ?_
  exact arrayNorm_reindex ((Equiv.prodComm ι (Fin 3 × Fin 3)).trans
    (Equiv.prodAssoc (Fin 3) (Fin 3) ι)) fun p => B.d (B.d W) p (t,x)

/-- The leaf Laplacian of a slab function. -/
theorem laplacian_lap {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s)
    (x : X) : laplacian (B.leaf_riemannian ht) (fun y => f (t,y)) x = B.lap f (t,x) :=
  B.laplacian_ds ht hf x

end Leaf

end Curvature.Optical.Lapse.Framed
