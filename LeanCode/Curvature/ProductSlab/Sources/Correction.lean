import Curvature.ProductSlab.Sources.Entries

/-!
# The acceleration identity in arrays

For `st:fd158-1:provisional`. With `R_i^j = k_ij + q^j_i` and `Z_i = ∑_j R_i^j a_j` the acceleration
identity is `b = n(Ta - Z)`, and `db = a ⊗ b + n(dTa - dZ)`. For `1/2 ≤ n ≤ 1` each of `b` and `Ta`
is bounded by the other one and `Z`, also after one frame derivative. The array `Y = TA₀` consists
of `Ta` and of the independent entries of `Tq`.
-/

open Module Set
open scoped ContDiff
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_contract arrayNorm_reindex)
open Framed (len len_nonneg)

variable {s : ℝ} {z : ChartPoint}

/-- The norms in the identity `b = e + n(t - w)`. -/
theorem arrayNorm_acceleration {I : Type*} [Fintype I] {b e t w : I → ℝ} {n : ℝ} (hn : 1/2 ≤ n)
    (hn' : n ≤ 1) (h : ∀ i, b i = e i + n * (t i - w i)) :
    arrayNorm b ≤ arrayNorm e + arrayNorm t + arrayNorm w ∧
      arrayNorm t ≤ 2 * arrayNorm b + 2 * arrayNorm e + arrayNorm w := by
  have hn₀ : 0 < n := by linarith
  have hi : |n⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hn₀)]
    exact (inv_le_comm₀ hn₀ two_pos).mpr (by linarith)
  have hb : b = fun i => e i + (n * t i + (-n) * w i) := funext fun i => (h i).trans (by ring)
  have ht : t = fun i => (n⁻¹ * b i + (-n⁻¹) * e i) + w i := funext fun i => by
    rw [h i]
    field_simp
    ring
  have ht₀ := arrayNorm_nonneg t
  have hw₀ := arrayNorm_nonneg w
  have hb₀ := arrayNorm_nonneg b
  have he₀ := arrayNorm_nonneg e
  constructor
  · conv_lhs => rw [hb]
    refine (arrayNorm_sum _ _).trans ((add_le_add le_rfl (arrayNorm_sum _ _)).trans ?_)
    rw [arrayNorm_smul,arrayNorm_smul,abs_neg,abs_of_pos hn₀,add_assoc]
    exact add_le_add le_rfl (add_le_add (mul_le_of_le_one_left ht₀ hn')
      (mul_le_of_le_one_left hw₀ hn'))
  · conv_lhs => rw [ht]
    refine (arrayNorm_sum _ _).trans (add_le_add ((arrayNorm_sum _ _).trans ?_) le_rfl)
    rw [arrayNorm_smul,arrayNorm_smul,abs_neg]
    exact add_le_add (mul_le_mul_of_nonneg_right hi hb₀) (mul_le_mul_of_nonneg_right hi he₀)

/-- The frame derivatives of a joined array. -/
theorem len_d_elim (B : Fields s) {I J : Type*} [Fintype I] [Fintype J] (U : I → ChartPoint → ℝ)
    (V : J → ChartPoint → ℝ) (y : ChartPoint) :
    len (B.d (Sum.elim U V)) y ≤ len (B.d U) y + len (B.d V) y ∧
      len (B.d U) y ≤ len (B.d (Sum.elim U V)) y ∧ len (B.d V) y ≤ len (B.d (Sum.elim U V)) y := by
  have h : len (B.d (Sum.elim U V)) y ^ 2 = len (B.d U) y ^ 2 + len (B.d V) y ^ 2 := by
    rw [len_d_sq,len_d_sq,len_d_sq,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine (DivCurl.arrayNorm_sq _).trans ((Fintype.sum_sum_type _).trans ?_)
    exact congrArg₂ (· + ·) (DivCurl.arrayNorm_sq _).symm (DivCurl.arrayNorm_sq _).symm
  have h₀ := len_nonneg (B.d (Sum.elim U V)) y
  have h₁ := len_nonneg (B.d U) y
  have h₂ := len_nonneg (B.d V) y
  refine ⟨(sq_le_sq₀ h₀ (add_nonneg h₁ h₂)).mp ?_,(sq_le_sq₀ h₁ h₀).mp ?_,(sq_le_sq₀ h₂ h₀).mp ?_⟩
  · nlinarith [mul_nonneg h₁ h₂]
  · nlinarith [sq_nonneg (len (B.d V) y)]
  · nlinarith [sq_nonneg (len (B.d U) y)]

theorem len_elim_le {I J : Type*} [Fintype I] [Fintype J] (U : I → ChartPoint → ℝ)
    (V : J → ChartPoint → ℝ) (y : ChartPoint) :
    len U y ≤ len (Sum.elim U V) y ∧ len V y ≤ len (Sum.elim U V) y :=
  ⟨arrayNorm_injective Sum.inl_injective fun i => Sum.elim U V i y,
    arrayNorm_injective Sum.inr_injective fun i => Sum.elim U V i y⟩

namespace Framed

variable (B : Framed s)

/-- The array `R_i^j = k_ij + q^j_i`, with the index `(i,j)`. -/
def mixing (p : Fin 3 × Fin 3) (z : ChartPoint) : ℝ := B.kk p.1 p.2 z + B.q (p.2,p.1) z

/-- The correction `Z_i = ∑_j R_i^j a_j`. -/
def correction (i : Fin 3) (z : ChartPoint) : ℝ := ∑ j, B.mixing (i,j) z * B.a j z

/-- The array `(Tq,b)` with all ordered rotation entries. -/
def rotationRate : (Fin 3 × Fin 3) ⊕ Fin 3 → ChartPoint → ℝ := Sum.elim (B.dt B.q) B.b

theorem mixing_smooth (p : Fin 3 × Fin 3) : ContDiffOn ℝ ∞ (B.mixing p) (slab s) :=
  (B.kk_smooth p.1 p.2).add (B.q_smooth (p.2,p.1))

theorem correction_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (B.correction i) (slab s) :=
  ContDiffOn.sum fun j _ => (B.mixing_smooth (i,j)).mul (B.a_smooth j)

theorem rotationRate_smooth (i) : ContDiffOn ℝ ∞ (B.rotationRate i) (slab s) := by
  rcases i with i | i
  exacts [B.timeArray_smooth B.q_smooth i,B.b_smooth i]

variable (hz : z ∈ slab s)
include hz

theorem mixing_len : len B.mixing z ≤ √2 * len B.pairs z + √2 * len B.pairs₀ z := by
  refine (arrayNorm_sum (fun p : Fin 3 × Fin 3 => B.kk p.1 p.2 z)
    fun p : Fin 3 × Fin 3 => B.q (p.2,p.1) z).trans (add_le_add ?_ ?_)
  · exact (B.kk_len hz).trans (B.spatial_len hz).le
  · refine le_of_eq_of_le ?_ (B.skew_temporal.bounds hz).2.1
    exact arrayNorm_reindex (Equiv.prodComm (Fin 3) (Fin 3)) fun p => B.q p z

theorem d_mixing_len :
    len (B.d B.mixing) z ≤ √2 * len (B.d B.pairs) z + √2 * len (B.d B.pairs₀) z := by
  have he : len (B.d B.mixing) z = arrayNorm fun p : Fin 3 × Fin 3 × Fin 3 =>
      -B.d B.spatial (p.1,(p.2.1,0,p.2.2.succ)) z + B.d B.q (p.1,(p.2.2,p.2.1)) z := by
    refine congrArg arrayNorm (funext fun p => ?_)
    rw [← B.ds_kk hz]
    exact B.ds_add (B.kk_smooth p.2.1 p.2.2) (B.q_smooth (p.2.2,p.2.1)) hz p.1
  rw [he]
  refine (arrayNorm_sum _ _).trans (add_le_add ?_ ?_)
  · rw [arrayNorm_neg,← B.d_spatial_len hz]
    refine arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 =>
      ((p.1,(p.2.1,0,p.2.2.succ)) : Fin 3 × Fin 3 × Fin 4 × Fin 4)) (fun p p' h => ?_)
      fun i => B.d B.spatial i z
    simp only [Prod.mk.injEq,Fin.succ_inj,true_and] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · refine le_of_eq_of_le ?_ (B.skew_temporal.d_bounds hz B).2.1
    exact arrayNorm_reindex ((Equiv.refl (Fin 3)).prodCongr (Equiv.prodComm (Fin 3) (Fin 3)))
      fun p => B.d B.q p z

omit hz in
theorem correction_len (z : ChartPoint) : len B.correction z ≤ len B.mixing z * len B.a z :=
  arrayNorm_vector (fun p => B.mixing p z) fun j => B.a j z

theorem d_correction_len : len (B.d B.correction) z ≤
    len (B.d B.mixing) z * len B.a z + len B.mixing z * len (B.d B.a) z := by
  have he : len (B.d B.correction) z = arrayNorm fun p : Fin 3 × Fin 3 =>
      (∑ j, B.d B.mixing (p.1,(p.2,j)) z * B.a j z) +
        ∑ j, B.mixing (p.2,j) z * B.d B.a (p.1,j) z := by
    refine congrArg arrayNorm (funext fun p => ?_)
    refine (B.ds_sum (fun j => (B.mixing_smooth (p.2,j)).mul (B.a_smooth j)) hz p.1).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => B.ds_mul (B.mixing_smooth (p.2,j)) (B.a_smooth j) hz p.1
  rw [he]
  refine (arrayNorm_sum _ _).trans (add_le_add ?_ ?_)
  · have h := arrayNorm_vector (I := Fin 3 × Fin 3)
      (fun p : (Fin 3 × Fin 3) × Fin 3 => B.d B.mixing (p.1.1,(p.1.2,p.2)) z) fun j => B.a j z
    refine h.trans_eq (congrArg (· * len B.a z) ?_)
    exact arrayNorm_reindex (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3)) fun p => B.d B.mixing p z
  · have h := arrayNorm_contract (fun p : Fin 3 × Fin 3 => B.mixing p z)
      fun p : Fin 3 × Fin 3 => B.d B.a (p.2,p.1) z
    have h₁ := arrayNorm_reindex (Equiv.prodComm (Fin 3) (Fin 3)) fun u : Fin 3 × Fin 3 =>
      ∑ j, B.mixing (u.1,j) z * B.d B.a (u.2,j) z
    have h₂ := arrayNorm_reindex (Equiv.prodComm (Fin 3) (Fin 3)) fun p => B.d B.a p z
    exact h₁.trans_le (h.trans_eq (congrArg (len B.mixing z * ·) h₂))

/-- The acceleration identity `b = n(Ta - Z)`. -/
theorem b_eq (i : Fin 3) : B.b i z = B.n z * (B.dt B.a i z - B.correction i z) := by
  refine (B.lapse_mixed hz i).trans (congrArg (B.n z * ·) (congrArg₂ (· - ·) ?_ ?_))
  · have h : EqOn (B.aa i) (B.a i) (slab s) := fun y hy => (B.log_lapse hy i).symm
    exact congrArg (fun L : ChartPoint →L[ℝ] ℝ => L (B.T z)) (fderivWithin_congr h (h hz))
  · exact Finset.sum_congr rfl fun j _ => congrArg (B.CC i j z * ·) (B.log_lapse hz j).symm

/-- The differentiated identity `db = a ⊗ b + n(dTa - dZ)`. -/
theorem d_b_eq (p : Fin 3 × Fin 3) : B.d B.b p z = Fields.tensorArray B.a B.b p z +
    B.n z * (B.d (B.dt B.a) p z - B.d B.correction p z) := by
  have ht := B.timeArray_smooth B.a_smooth p.2
  have hc := B.correction_smooth p.2
  have h₁ : B.d B.b p z =
      B.ds (fun y => B.n y * (B.dt B.a p.2 y - B.correction p.2 y)) p.1 z :=
    B.ds_congr hz (fun y hy => B.b_eq hy p.2) p.1
  have h₂ : B.ds B.n p.1 z = B.n z * B.a p.1 z :=
    (B.ds_lapse hz p.1).trans (congrArg (B.n z * ·) (B.log_lapse hz p.1).symm)
  rw [h₁,B.ds_mul B.lapse_smooth (ht.sub hc) hz,B.ds_sub ht hc hz,h₂,Fields.tensorArray,
    B.b_eq hz p.2]
  change B.n z * B.a p.1 z * _ + B.n z * (B.ds (B.dt B.a p.2) p.1 z - _) = _ +
    B.n z * (B.ds (B.dt B.a p.2) p.1 z - B.ds (B.correction p.2) p.1 z)
  ring

variable (hn : 1/2 ≤ B.n z ∧ B.n z ≤ 1)
include hn

/-- Both directions of the identity, without and with a frame derivative. -/
theorem acceleration_len :
    (len B.b z ≤ len (B.dt B.a) z + len B.correction z ∧
      len (B.dt B.a) z ≤ 2 * len B.b z + len B.correction z) ∧
    len (B.d B.b) z ≤ len (Fields.tensorArray B.a B.b) z + len (B.d (B.dt B.a)) z +
        len (B.d B.correction) z ∧
      len (B.d (B.dt B.a)) z ≤ 2 * len (B.d B.b) z + 2 * len (Fields.tensorArray B.a B.b) z +
        len (B.d B.correction) z := by
  constructor
  · have h := arrayNorm_acceleration (b := fun i => B.b i z) (e := fun _ => 0)
      (t := fun i => B.dt B.a i z) (w := fun i => B.correction i z) hn.1 hn.2
      fun i => (B.b_eq hz i).trans (zero_add _).symm
    have h₀ : arrayNorm (fun _ : Fin 3 => (0:ℝ)) = 0 := by simp [arrayNorm]
    rw [h₀,zero_add,mul_zero,add_zero] at h
    exact h
  · exact arrayNorm_acceleration (b := fun p => B.d B.b p z)
      (e := fun p => Fields.tensorArray B.a B.b p z) (t := fun p => B.d (B.dt B.a) p z)
      (w := fun p => B.d B.correction p z) hn.1 hn.2 fun p => B.d_b_eq hz p

/-- The array `Y = TA₀` is controlled by `(Tq,b)` and the correction, also after one derivative. -/
theorem Y_len : len B.Y z ≤ 3 * len B.rotationRate z + 1 * len B.correction z ∧
    len (B.d B.Y) z ≤ 3 * len (B.d B.rotationRate) z +
      2 * len (Fields.tensorArray B.a B.b) z + 1 * len (B.d B.correction) z := by
  obtain ⟨⟨-,h₁⟩,-,h₂⟩ := B.acceleration_len hz hn
  have h₃ := (B.skew_rate.bounds hz).2.2
  have h₄ := (B.skew_rate.d_bounds hz B).2.2
  obtain ⟨h₅,h₆⟩ := len_elim_le (B.dt B.q) B.b z
  obtain ⟨-,h₇,h₈⟩ := len_d_elim B.toFields (B.dt B.q) B.b z
  constructor
  · change _ ≤ 3 * len (Sum.elim (B.dt B.q) B.b) z + _
    linarith
  · change _ ≤ 3 * len (B.d (Sum.elim (B.dt B.q) B.b)) z + _ + _
    linarith

end Framed

end Curvature.Optical.Lapse
