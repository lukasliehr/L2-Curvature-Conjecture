import Curvature.Strategy.Framed.Estimates.LeafFrame

/-!
# The commutator of the leaf Laplacian with a frame derivative

For `st:fd154-3:spatial-lapse-source`. With the commutator coefficients `c = r - rᵗ` of the
spatial frame and the trace `β` of its rotation entries r, `[Δ,e_i]f` consists of the products
`c d²f`, `dc df`, `β c df` and `dβ df`. All of them are bounded by the lengths of r and dr.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_product arrayNorm_reindex)

/-- The Cauchy–Schwarz inequality for finite arrays. -/
theorem arrayNorm_pairing {ι : Type*} [Fintype ι] (P Q : ι → ℝ) :
    |∑ i, P i * Q i| ≤ arrayNorm P * arrayNorm Q := by
  rw [arrayNorm,arrayNorm,← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

namespace Framed

variable {s : ℝ} (B : Framed s) {z : ChartPoint} {f : ChartPoint → ℝ}

/-- The leaf Laplacian of a slab function, written in the frame. -/
def lap (f : ChartPoint → ℝ) (z : ChartPoint) : ℝ :=
  ∑ l : Fin 3, (B.ds (B.ds f l) l z + B.rotationTrace l z * B.ds f l z)

/-- The ordered second frame derivatives `e_i e_j f`. -/
def frameSecond (f : ChartPoint → ℝ) (p : Fin 3 × Fin 3) : ChartPoint → ℝ := B.ds (B.ds f p.2) p.1

theorem frameSecond_smooth (hf : ContDiffOn ℝ ∞ f (slab s)) (p : Fin 3 × Fin 3) :
    ContDiffOn ℝ ∞ (B.frameSecond f p) (slab s) := B.ds_smooth (B.ds_smooth hf _) _

/-- The derivative of the Laplacian along a frame vector. -/
theorem ds_lap (hf : ContDiffOn ℝ ∞ f (slab s)) (hz : z ∈ slab s) (i : Fin 3) :
    B.ds (B.lap f) i z = ∑ l : Fin 3, (B.ds (B.ds (B.ds f l) l) i z +
      (B.ds (B.rotationTrace l) i z * B.ds f l z + B.rotationTrace l z * B.ds (B.ds f l) i z)) := by
  have h₁ (l : Fin 3) := B.ds_smooth hf l
  have h₂ (l : Fin 3) := B.ds_smooth (h₁ l) l
  have h₃ (l : Fin 3) := (B.rotationTrace_smooth l).mul (h₁ l)
  refine (B.ds_sum (F := fun l y => B.ds (B.ds f l) l y + B.rotationTrace l y * B.ds f l y)
    (fun l => (h₂ l).add (h₃ l)) hz i).trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [B.ds_add (h₂ l) (h₃ l) hz,B.ds_mul (B.rotationTrace_smooth l) (h₁ l) hz]

/-- The second derivative of `e_i f` along `e_l`, commuted through both derivatives. -/
theorem ds_triple (hf : ContDiffOn ℝ ∞ f (slab s)) (hz : z ∈ slab s) (l i : Fin 3) :
    B.ds (B.ds (B.ds f i) l) l z = B.ds (B.ds (B.ds f l) l) i z +
      ∑ m : Fin 3, B.bracket₃ l i m z * B.ds (B.ds f l) m z +
        ∑ m : Fin 3, (B.ds (B.bracket₃ l i m) l z * B.ds f m z +
          B.bracket₃ l i m z * B.ds (B.ds f m) l z) := by
  have h₁ (l : Fin 3) := B.ds_smooth hf l
  have h₂ (m : Fin 3) := (B.bracket₃_smooth l i m).mul (h₁ m)
  rw [B.ds_congr hz (fun y hy => B.commutator_ds hf hy l i) l,
    B.ds_add (B.ds_smooth (h₁ l) i) (.sum fun m _ => h₂ m) hz,
    B.ds_sum (F := fun m y => B.bracket₃ l i m y * B.ds f m y) h₂ hz,
    B.commutator_ds (h₁ l) hz l i]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  exact B.ds_mul (B.bracket₃_smooth l i m) (h₁ m) hz l

/-- The four products in the commutator `[Δ,e_i]f`. -/
theorem lap_commutator (hf : ContDiffOn ℝ ∞ f (slab s)) (hz : z ∈ slab s) (i : Fin 3) :
    B.lap (B.ds f i) z = B.ds (B.lap f) i z +
      ∑ p : Fin 3 × Fin 3, B.bracket₃ p.1 i p.2 z * B.frameSecond f (p.2,p.1) z +
      ∑ p : Fin 3 × Fin 3, B.bracket₃ p.1 i p.2 z * B.frameSecond f p z +
      ∑ p : Fin 3 × Fin 3, B.ds (B.bracket₃ p.1 i p.2) p.1 z * B.ds f p.2 z +
      ∑ p : Fin 3 × Fin 3, B.bracket₃ p.1 i p.2 z * (B.rotationTrace p.1 z * B.ds f p.2 z) -
      ∑ l : Fin 3, B.ds (B.rotationTrace l) i z * B.ds f l z := by
  simp only [Fintype.sum_prod_type]
  rw [B.ds_lap hf hz,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : ∑ m : Fin 3, B.bracket₃ l i m z * (B.rotationTrace l z * B.ds f m z) =
      B.rotationTrace l z * ∑ m : Fin 3, B.bracket₃ l i m z * B.ds f m z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [B.ds_triple hf hz l i,B.commutator_ds hf hz l i,h,Finset.sum_add_distrib]
  simp only [frameSecond]
  ring

section Lengths

theorem bracket₃_len (i : Fin 3) :
    arrayNorm (fun p : Fin 3 × Fin 3 => B.bracket₃ p.1 i p.2 z) ≤ 2 * len B.rotationArray z := by
  have h₁ : arrayNorm (fun p : Fin 3 × Fin 3 => B.A p.1.succ z p.2.succ i.succ) ≤
      len B.rotationArray z :=
    arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 => ((p.1,p.2,i) : Fin 3 × Fin 3 × Fin 3))
      (fun p q h => by
        simp only [Prod.mk.injEq,and_true] at h
        exact Prod.ext h.1 h.2) fun a => B.rotationArray a z
  have h₂ : arrayNorm (fun p : Fin 3 × Fin 3 => B.A i.succ z p.2.succ p.1.succ) ≤
      len B.rotationArray z :=
    arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 => ((i,p.2,p.1) : Fin 3 × Fin 3 × Fin 3))
      (fun p q h => by
        simp only [Prod.mk.injEq,true_and] at h
        exact Prod.ext h.2 h.1) fun a => B.rotationArray a z
  refine (arrayNorm_two _ _).trans ?_
  linarith only [h₁,h₂]

theorem d_bracket₃_len (hz : z ∈ slab s) (i : Fin 3) :
    arrayNorm (fun p : Fin 3 × Fin 3 => B.ds (B.bracket₃ p.1 i p.2) p.1 z) ≤
      2 * len (B.d B.rotationArray) z := by
  have h₁ : arrayNorm (fun p : Fin 3 × Fin 3 =>
      B.ds (fun y => B.A p.1.succ y p.2.succ i.succ) p.1 z) ≤ len (B.d B.rotationArray) z :=
    arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 =>
      ((p.1,p.1,p.2,i) : Fin 3 × Fin 3 × Fin 3 × Fin 3)) (fun p q h => by
        simp only [Prod.mk.injEq,and_true] at h
        exact Prod.ext h.1 h.2.2) fun a => B.d B.rotationArray a z
  have h₂ : arrayNorm (fun p : Fin 3 × Fin 3 =>
      B.ds (fun y => B.A i.succ y p.2.succ p.1.succ) p.1 z) ≤ len (B.d B.rotationArray) z :=
    arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 =>
      ((p.1,i,p.2,p.1) : Fin 3 × Fin 3 × Fin 3 × Fin 3)) (fun p q h => by
        simp only [Prod.mk.injEq,true_and] at h
        exact Prod.ext h.1 h.2.1) fun a => B.d B.rotationArray a z
  have he : (fun p : Fin 3 × Fin 3 => B.ds (B.bracket₃ p.1 i p.2) p.1 z) = fun p =>
      B.ds (fun y => B.A p.1.succ y p.2.succ i.succ) p.1 z -
        B.ds (fun y => B.A i.succ y p.2.succ p.1.succ) p.1 z :=
    funext fun p => B.ds_sub (B.A_smooth _ _ _) (B.A_smooth _ _ _) hz p.1
  rw [he]
  refine (arrayNorm_two _ _).trans ?_
  linarith only [h₁,h₂]

private theorem trace_le {P : Fin 3 × Fin 3 × Fin 3 → ℝ} :
    arrayNorm (fun i : Fin 3 => ∑ l : Fin 3, P (l,l,i)) ≤ 2 * arrayNorm P := by
  have h₁ : arrayNorm (fun i : Fin 3 => ∑ l : Fin 3, P (l,l,i)) ^ 2 ≤ 3 * arrayNorm P ^ 2 := by
    rw [DivCurl.arrayNorm_sq,DivCurl.arrayNorm_sq]
    have h (i : Fin 3) : (∑ l : Fin 3, P (l,l,i)) ^ 2 ≤ 3 * ∑ l : Fin 3, P (l,l,i) ^ 2 := by
      simp only [Fin.sum_univ_three]
      nlinarith only [sq_nonneg (P (0,0,i) - P (1,1,i)),sq_nonneg (P (0,0,i) - P (2,2,i)),
        sq_nonneg (P (1,1,i) - P (2,2,i))]
    refine (Finset.sum_le_sum fun i _ => h i).trans ?_
    rw [← Finset.mul_sum,Fintype.sum_prod_type,Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) zero_le_three
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun m => ∑ i, P (l,m,i) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  have h₀ := arrayNorm_nonneg P
  refine le_of_sq_le_sq (h₁.trans ?_) (by positivity)
  nlinarith only [sq_nonneg (arrayNorm P)]

theorem rotationTrace_len : len B.rotationTrace z ≤ 2 * len B.rotationArray z :=
  trace_le (P := fun p => B.rotationArray p z)

theorem d_rotationTrace_len (hz : z ∈ slab s) (i : Fin 3) :
    arrayNorm (fun l : Fin 3 => B.ds (B.rotationTrace l) i z) ≤
      2 * len (B.d B.rotationArray) z := by
  have h₁ (l : Fin 3) : B.ds (B.rotationTrace l) i z =
      ∑ m : Fin 3, B.ds (B.rotationArray (m,m,l)) i z :=
    B.ds_sum (F := fun m => B.rotationArray (m,m,l)) (fun m => B.rotationArray_smooth _) hz i
  have he : (fun l : Fin 3 => B.ds (B.rotationTrace l) i z) = fun l => ∑ m : Fin 3,
      B.d B.rotationArray (i,m,m,l) z :=
    funext fun l => (h₁ l).trans (Finset.sum_congr rfl fun m _ => rfl)
  rw [he]
  refine (trace_le (P := fun p => B.d B.rotationArray (i,p) z)).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 =>
    ((i,p) : Fin 3 × Fin 3 × Fin 3 × Fin 3)) (fun p q h => (Prod.ext_iff.mp h).2)
      fun a => B.d B.rotationArray a z

end Lengths

private theorem frameSecond_swap :
    arrayNorm (fun p : Fin 3 × Fin 3 => B.frameSecond f (p.2,p.1) z) =
    len (B.frameSecond f) z :=
  arrayNorm_reindex (Equiv.prodComm (Fin 3) (Fin 3)) fun p => B.frameSecond f p z

/-- The commutator is bounded by the products of the rotation entries, their derivatives and the
derivatives of the function. -/
theorem lap_commutator_le (hf : ContDiffOn ℝ ∞ f (slab s)) (hz : z ∈ slab s) (i : Fin 3) :
    |B.lap (B.ds f i) z - B.ds (B.lap f) i z| ≤
      4 * (len B.rotationArray z * len (B.frameSecond f) z) +
        (6 * (len (B.d B.rotationArray) z * len (B.ds f) z) +
          4 * (len B.rotationArray z * len B.rotationArray z * len (B.ds f) z)) := by
  have hr := len_nonneg B.rotationArray z
  have hf₀ := len_nonneg (B.ds f) z
  have hs := len_nonneg (B.frameSecond f) z
  have h₁ := (arrayNorm_pairing (fun p : Fin 3 × Fin 3 => B.bracket₃ p.1 i p.2 z)
    fun p => B.frameSecond f (p.2,p.1) z).trans
      (mul_le_mul_of_nonneg_right (B.bracket₃_len i) (arrayNorm_nonneg _))
  rw [B.frameSecond_swap] at h₁
  have h₂ := (arrayNorm_pairing (fun p : Fin 3 × Fin 3 => B.bracket₃ p.1 i p.2 z)
    fun p => B.frameSecond f p z).trans
      (mul_le_mul_of_nonneg_right (B.bracket₃_len i) (arrayNorm_nonneg _))
  have hq : arrayNorm (fun p : Fin 3 × Fin 3 => B.ds f p.2 z) ≤ 2 * len (B.ds f) z := by
    have h := arrayNorm_product (fun _ : Fin 3 => (1:ℝ)) fun m : Fin 3 => B.ds f m z
    simp only [one_mul] at h
    rw [h]
    refine mul_le_mul_of_nonneg_right ?_ hf₀
    rw [arrayNorm]
    norm_num
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₃ := (arrayNorm_pairing (fun p : Fin 3 × Fin 3 => B.ds (B.bracket₃ p.1 i p.2) p.1 z)
    fun p => B.ds f p.2 z).trans (mul_le_mul (B.d_bracket₃_len hz i) hq (arrayNorm_nonneg _)
      (mul_nonneg zero_le_two (len_nonneg _ _)))
  have hp : arrayNorm (fun p : Fin 3 × Fin 3 => B.rotationTrace p.1 z * B.ds f p.2 z) ≤
      2 * len B.rotationArray z * len (B.ds f) z := by
    rw [arrayNorm_product (fun l => B.rotationTrace l z) fun m => B.ds f m z]
    exact mul_le_mul_of_nonneg_right B.rotationTrace_len hf₀
  have h₄ := (arrayNorm_pairing (fun p : Fin 3 × Fin 3 => B.bracket₃ p.1 i p.2 z)
    fun p => B.rotationTrace p.1 z * B.ds f p.2 z).trans (mul_le_mul (B.bracket₃_len i) hp
      (arrayNorm_nonneg _) (mul_nonneg zero_le_two hr))
  have h₅ := (arrayNorm_pairing (fun l : Fin 3 => B.ds (B.rotationTrace l) i z)
    fun l => B.ds f l z).trans (mul_le_mul_of_nonneg_right (B.d_rotationTrace_len hz i)
      (arrayNorm_nonneg _))
  rw [B.lap_commutator hf hz i]
  change _ ≤ 2 * len (B.d B.rotationArray) z * len (B.ds f) z at h₅
  change _ ≤ 2 * len B.rotationArray z * len (B.frameSecond f) z at h₂
  rw [abs_le] at h₁ h₂ h₃ h₄ h₅ ⊢
  constructor
  · linarith only [h₁.1,h₂.1,h₃.1,h₄.1,h₅.2]
  · linarith only [h₁.2,h₂.2,h₃.2,h₄.2,h₅.1]

end Framed
end Curvature.Optical.Lapse
