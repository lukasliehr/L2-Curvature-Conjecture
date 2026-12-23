import Curvature.Optical.FixedFace.Current.Divergence
import Curvature.Optical.FixedFace.Current.HalfLeaf
import Curvature.Optical.Lapse.Leaf.Lengths

/-!
# The divergence of the cut-off current on the half leaf

For `st:fd109-1:cutoff-flux`. In the adapted frame the current of the second fundamental form has
the arrays `k_ij` and `(∇k)_lij`, its connection coefficients are the spatial connection entries,
and the identification of the frames is parallel. The curvature of the coefficients costs
`|dA|+|A|²`, so the divergence is bounded by `|dA|²+|A|⁴+|dλ|²|A|²`.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open Bel (ChartPoint ChartSpace)
open Cylinder (Base)
open Heat.Plane (X)
open DivCurl (arrayNorm arrayNorm_sq arrayNorm_nonneg)
open Lapse.Framed (len len_nonneg)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) {t : ℝ} {v : ℝ} {z : Base}

/-- The leaf current `J_F(e_i)` of the second fundamental form in the adapted frame. -/
def leafCurrent (B : Lapse.Data S Λ η) (i : Fin 3) (p : ChartPoint) : ℝ :=
  ∑ j, ∑ a, (B.kk j a p * B.dkk j i a p - B.kk i a p * B.dkk j j a p)

/-- The spatial connection entries in the leaf coordinates. -/
def leafConn (t : ℝ) (i l j : Fin 3) (z : Base) : ℝ := B.A i.succ (C.onLeaf t z) l.succ j.succ

/-- The entries of the second fundamental form in the leaf coordinates. -/
def leafEntry (t : ℝ) (j a : Fin 3) (z : Base) : ℝ := B.kk j a (C.onLeaf t z)

private theorem entry_le {ι : Type*} [Fintype ι] (U : ι → ChartPoint → ℝ) (i : ι)
    (p : ChartPoint) : |U i p| ≤ len U p := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => U i p ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i))

variable (ht : t ∈ Icc 0 S)
include ht

theorem leafConn_smooth (i l j : Fin 3) : ContDiffOn ℝ ∞ (C.leafConn t i l j) (half v) :=
  (C.comp_smooth ht (B.A_smooth i.succ l.succ j.succ)).contDiffOn

theorem leafEntry_smooth (j a : Fin 3) : ContDiffOn ℝ ∞ (C.leafEntry t j a) (half v) :=
  (C.comp_smooth ht (B.kk_smooth j a)).contDiffOn

theorem leafConn_skew (z : Base) (i l j : Fin 3) :
    C.leafConn t i l j z = -C.leafConn t i j l z := by
  have h := B.Aform_skew (C.onLeaf_mem ht z) (B.e i.succ (C.onLeaf t z)) l.succ j.succ
  rw [Connection.sign_succ,Connection.sign_succ,one_mul,one_mul] at h
  exact h

theorem first_leaf (hz : z ∈ half v) (i j a : Fin 3) :
    firstArray (half v) (C.leafFrame t) (C.leafConn t) (C.leafEntry t) i j a z =
      B.dkk i j a (C.onLeaf t z) := by
  have h := C.along_leaf ht (B.kk_smooth j a) hz i
  rw [B.ds_kk (C.onLeaf_mem ht z)] at h
  rw [firstArray,Lapse.Framed.dkk]
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) h rfl) rfl

theorem current_leaf (hz : z ∈ half v) (i : Fin 3) :
    currentArray (half v) (C.leafFrame t) (C.leafConn t) (C.leafEntry t) i z =
      leafCurrent B i (C.onLeaf t z) := by
  rw [currentArray,leafCurrent]
  simp only [C.first_leaf ht hz]
  rfl

theorem curvature_leaf (hz : z ∈ half v) (i j l k : Fin 3) :
    |curvatureArray (C.leafForm t) (half v) (C.leafFrame t) (C.leafConn t) i j l k z| ≤
      2 * len (B.d B.spatial) (C.onLeaf t z) + 12 * len B.spatial (C.onLeaf t z) ^ 2 := by
  let p := C.onLeaf t z
  have hA (i l j : Fin 3) : |C.leafConn t i l j z| ≤ len B.spatial p :=
    entry_le B.spatial (i,l.succ,j.succ) p
  have hd (i j l k : Fin 3) : |along (half v) (C.leafFrame t) (C.leafConn t j l k) i z| ≤
      len (B.d B.spatial) p := by
    have h := C.along_leaf ht (B.A_smooth j.succ l.succ k.succ) hz i
    refine (congrArg abs h).trans_le ?_
    exact entry_le (B.d B.spatial) (i,(j,l.succ,k.succ)) p
  have hm := len_nonneg B.spatial p
  have hp (a b c a' b' c' : Fin 3) : |C.leafConn t a b c z * C.leafConn t a' b' c' z| ≤
      len B.spatial p ^ 2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (hA _ _ _) (hA _ _ _) (abs_nonneg _) hm
  have hs {u : Fin 3 → ℝ} {c : ℝ} (hu : ∀ m, |u m| ≤ c) : |∑ m, u m| ≤ 3 * c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => hu m).trans ?_)
    simp
  have h₁ : |∑ m, (C.leafConn t i l m z * C.leafConn t j m k z -
      C.leafConn t j l m z * C.leafConn t i m k z)| ≤ 3 * (2 * len B.spatial p ^ 2) := by
    refine hs fun m => (abs_sub _ _).trans ?_
    linarith only [hp i l m j m k,hp j l m i m k]
  have h₂ : |∑ m, (conn (C.leafForm t) (half v) (C.leafFrame t) i m j z -
      conn (C.leafForm t) (half v) (C.leafFrame t) j m i z) * C.leafConn t m l k z| ≤
        3 * (2 * len B.spatial p ^ 2) := by
    refine hs fun m => ?_
    rw [C.conn_leaf ht hz,C.conn_leaf ht hz,sub_mul]
    change |C.leafConn t i m j z * _ - C.leafConn t j m i z * _| ≤ _
    refine (abs_sub _ _).trans ?_
    linarith only [hp i m j m l k,hp j m i m l k]
  rw [curvatureArray]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) h₁))
    h₂).trans ?_)
  linarith only [hd i j l k,hd j i l k]

theorem curvatureSq_leaf (hz : z ∈ half v) :
    √(curvatureSq (curvatureArray (C.leafForm t) (half v) (C.leafFrame t) (C.leafConn t)) z) ≤
      9 * (2 * len (B.d B.spatial) (C.onLeaf t z) + 12 * len B.spatial (C.onLeaf t z) ^ 2) := by
  have hn : 0 ≤ 2 * len (B.d B.spatial) (C.onLeaf t z) + 12 * len B.spatial (C.onLeaf t z) ^ 2 :=
    add_nonneg (mul_nonneg zero_le_two (len_nonneg _ _)) (by positivity)
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) hn,?_⟩
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun l _ => sq_le_sq' (neg_le_of_abs_le (C.curvature_leaf ht hz i j l k))
      (le_of_abs_le (C.curvature_leaf ht hz i j l k))).trans (le_of_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem arraySq_leaf : arraySq (C.leafEntry t) z ≤ len B.spatial (C.onLeaf t z) ^ 2 := by
  have h := pow_le_pow_left₀ (arrayNorm_nonneg _) (B.kk_len (C.onLeaf_mem ht z)) 2
  rw [arrayNorm_sq,Fintype.sum_prod_type] at h
  exact h

theorem tripleSq_leaf (hz : z ∈ half v) :
    tripleSq (firstArray (half v) (C.leafFrame t) (C.leafConn t) (C.leafEntry t)) z ≤
      (len (B.d B.spatial) (C.onLeaf t z) + 2 * len B.spatial (C.onLeaf t z) ^ 2) ^ 2 := by
  have h := pow_le_pow_left₀ (arrayNorm_nonneg _) (B.dkk_len (C.onLeaf_mem ht z)) 2
  rw [arrayNorm_sq,Fintype.sum_prod_type] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by
    rw [C.first_leaf ht hz]

/-- The divergence of the cut-off leaf current. -/
theorem divergence_leaf {m : Base → ℝ} (hm : ContDiff ℝ ∞ m) (h₁ : ∀ z, m z ^ 2 ≤ 1) {d : ℝ}
    (hd : ∀ z ∈ half v, ∑ i, along (half v) (C.leafFrame t) m i z ^ 2 ≤ d) (hz : z ∈ half v) :
    |Chart.divergenceWithin (C.leafForm t) (half v) (fun y => ∑ i, currentArray (half v)
      (C.leafFrame t) (C.leafConn t) (fun j a y => m y * C.leafEntry t j a y) i y •
        C.leafFrame t i y) z| ≤
      10000 * (len (B.d B.spatial) (C.onLeaf t z) ^ 2 + len B.spatial (C.onLeaf t z) ^ 4) +
        12 * d * len B.spatial (C.onLeaf t z) ^ 2 := by
  have F := C.leaf_faceFrame ht v
  have hf (j a : Fin 3) := C.leafEntry_smooth (v := v) ht j a
  have H := F.divergence_current (fun i l j => C.leafConn_smooth ht i l j)
    (fun z _ => C.leafConn_skew ht z) (f := fun j a y => m y * C.leafEntry t j a y)
    (fun j a => hm.contDiffOn.mul (hf j a)) hz
  have hq : ∑ i, ∑ j, ∑ l, (C.leafConn t i l j z -
      conn (C.leafForm t) (half v) (C.leafFrame t) i l j z) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
      rw [C.conn_leaf ht hz,leafConn,sub_self,zero_pow two_ne_zero]
  rw [hq,Real.sqrt_zero,zero_mul,zero_mul,add_zero] at H
  let P := firstArray (half v) (C.leafFrame t) (C.leafConn t)
    (fun j a y => m y * C.leafEntry t j a y)
  let P₀ := firstArray (half v) (C.leafFrame t) (C.leafConn t) (C.leafEntry t)
  have hP : tripleSq P z ≤ 2 * tripleSq P₀ z +
      2 * (∑ i, along (half v) (C.leafFrame t) m i z ^ 2) * arraySq (C.leafEntry t) z :=
    tripleSq_mul_le (h₁ z) fun i j a => F.first_mul hm.contDiffOn hf hz i j a
  have hc := curlSq_le P z
  have ht' := traceSq_le P z
  have h₀ := tripleSq_nonneg P z
  have hc₀ : 0 ≤ curlSq P z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht₀ : 0 ≤ traceSq P z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : arraySq (fun j a y => m y * C.leafEntry t j a y) z ≤
      len B.spatial (C.onLeaf t z) ^ 2 := by
    refine le_trans ?_ (C.arraySq_leaf ht)
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (h₁ z)
  have ha₀ := arraySq_nonneg (fun j a y => m y * C.leafEntry t j a y) z
  have he := C.arraySq_leaf ht (z := z)
  have he₀ := arraySq_nonneg (C.leafEntry t) z
  have h₃ := C.tripleSq_leaf ht hz
  have hR := C.curvatureSq_leaf ht hz
  set M := len (B.d B.spatial) (C.onLeaf t z)
  set a := len B.spatial (C.onLeaf t z)
  have hM : 0 ≤ M := len_nonneg _ _
  have hRa := mul_le_mul hR ha ha₀ (mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg zero_le_two hM) (by positivity)))
  have hda : (∑ i, along (half v) (C.leafFrame t) m i z ^ 2) * arraySq (C.leafEntry t) z ≤
      d * a ^ 2 := mul_le_mul (hd z hz) he he₀
        ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hd z hz))
  have hP' : tripleSq P z ≤ 2 * (M + 2 * a ^ 2) ^ 2 + 2 * (d * a ^ 2) := by
    linarith only [hP,h₃,hda]
  have h₄ : |tripleSq P z - 1/2 * curlSq P z - traceSq P z| ≤ 6 * tripleSq P z :=
    abs_le.mpr ⟨by linarith only [hc,ht',h₀],by linarith only [hc₀,ht₀,h₀]⟩
  have h₅ := (abs_sub_abs_le_abs_sub _ _).trans H
  have h₆ : 0 ≤ (M - a ^ 2) ^ 2 := sq_nonneg _
  have h₇ : a ^ 4 = (a ^ 2) ^ 2 := by ring
  rw [h₇]
  nlinarith only [h₄,h₅,hP',hRa,h₆,sq_nonneg M,sq_nonneg (a ^ 2)]

end Curvature.Optical.FixedFace.Charts
