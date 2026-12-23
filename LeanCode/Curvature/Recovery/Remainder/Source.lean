import Curvature.Recovery.Remainder.Factors

/-!
# The products in the Laplacian of the time derivative of the remainder

For `st:fd175-2:w-hessian`. The source of `Δw` consists of the products `X dZ`, `Z²`, `ZXH` and
`X²H²`. Suppose that at a given exponent all the products of jets of these four kinds with the total
order at most `m - 1` have a common bound. Then `Δd^(m-1)w` has the same bound, by the temporal
source formula, the ordered product rule and the commutator of a word with the Laplacian.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Mat Setting)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Optical.FixedFace (Dominated)

/-! ### The terms of the scalar commutator -/

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ : Type*}

/-- The terms `k d²U`, `k r dU`, `a dV`, `k² V` and `k a dU` in `ΔV - TΔU` for `V = TU`. -/
def commutatorList (U V : M → κ → ℝ) := joined (tensorField (secondField C) (jet C 2 U))
  (joined (tensorField (secondField C) (tensorField (spatialField C) (grad C U)))
    (joined (tensorField (accelerationField C) (grad C V))
      (joined (tensorField (secondField C) (tensorField (secondField C) V))
        (tensorField (secondField C) (tensorField (accelerationField C) (grad C U))))))

/-- The coefficients of these terms. -/
def commutatorSum : ((Fin 3 × Fin 3) × (Fin 2 → Fin 3) × κ ⊕ ((Fin 3 × Fin 3) ×
    (Fin 3 × Fin 4 × Fin 4) × Fin 3 × κ ⊕ (Fin 3 × Fin 3 × κ ⊕ ((Fin 3 × Fin 3) ×
      (Fin 3 × Fin 3) × κ ⊕ (Fin 3 × Fin 3) × Fin 3 × Fin 3 × κ))) → ℝ) →ₗ[ℝ] κ → ℝ :=
  (-2:ℝ) • gather (fun (a : Fin 3 × Fin 3) b => .inl (a,(![a.1,a.2],b))) +
  (2:ℝ) • gather (fun (a : Fin 3 × Fin 3 × Fin 3) b =>
    .inr (.inl ((a.1,a.2.1),(a.1,a.2.2.succ,a.2.1.succ),(a.2.2,b)))) +
  (-2:ℝ) • gather (fun (a : Fin 3) b => .inr (.inr (.inl (a,(a,b))))) +
  (-1:ℝ) • gather (fun (a : Fin 3 × Fin 3) b => .inr (.inr (.inr (.inl (a,(a,b)))))) +
  (-2:ℝ) • gather (fun (a : Fin 3 × Fin 3) b => .inr (.inr (.inr (.inr (a,(a.1,(a.2,b)))))))

/-- The commutator of the normal derivative with the Laplacian as a fixed linear map. -/
theorem commutator_list (hv : C.metric.Vacuum) {U : M → κ → ℝ} (hU : SmoothArray I U) (p : M) :
    lapField C (time C U) p =
      time C (lapField C U) p + commutatorSum (commutatorList C U (time C U) p) := by
  funext b
  rw [TimeSource.laplacian_time C hv hU p b,Pi.add_apply]
  simp only [commutatorSum,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    gather_apply,Fintype.sum_prod_type,smul_eq_mul]
  change _ = _ + (-2 * ∑ i, ∑ j, C.k i j p * jet C 2 U p (![i,j],b) +
    2 * ∑ i, ∑ j, ∑ l, C.k i j p * (C.r i p l j * grad C U p (l,b)) +
    -2 * ∑ i, C.a i p * grad C (time C U) p (i,b) +
    -1 * ∑ i, ∑ j, C.k i j p * (C.k i j p * time C U p b) +
    -2 * ∑ i, ∑ j, C.k i j p * (C.a i p * grad C U p (j,b)))
  have h₁ : C.normSqK p * time C U p b = ∑ i, ∑ j, C.k i j p * (C.k i j p * time C U p b) := by
    rw [Connection.Setting.normSqK,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [sq,mul_assoc]
  rw [h₁]
  simp only [mul_assoc]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem smooth_plus {U V : M → κ → ℝ} (hU : SmoothArray I U) (hV : SmoothArray I V) :
    SmoothArray I fun p => U p + V p := fun b => (hU b).add (hV b)

theorem commutatorList_smooth {U V : M → κ → ℝ} (hU : SmoothArray I U) (hV : SmoothArray I V) :
    SmoothArray I (commutatorList C U V) :=
  have hk := secondField_smooth C
  have ha := (fields_smooth C).2.2.2.2.1
  (hk.tensor (hU.jet 2)).joined ((hk.tensor ((fields_smooth C).1.tensor hU.grad)).joined
    ((ha.tensor hV.grad).joined ((hk.tensor (hk.tensor hV)).joined
      (hk.tensor (ha.tensor hU.grad)))))

/-- The rows of the table for `T(ΔE₀)` consist of smooth arrays. -/
theorem tables_smooth {B : Fin 3 → M → Mat} (hB : ∀ l u v, SmoothScalar I fun p => B l p u v) :
    SmoothArray I (TimeSource.tableOne C B) ∧ SmoothArray I (TimeSource.tableTwo C B) ∧
    SmoothArray I (TimeSource.tableThree C B) ∧ SmoothArray I (TimeSource.tableFour C B) ∧
    SmoothArray I (TimeSource.tableFive C) := by
  obtain ⟨hA,-,hF,hR,ha,-⟩ := fields_smooth C
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have hd := hb.grad (C := C)
  have hT := hb.time (C := C)
  have hdT := hT.grad (C := C)
  have hdA := hA.grad (C := C)
  have hTA := hA.time (C := C)
  refine ⟨(hR.grad.tensor hd).joined ((hR.tensor hdT).joined
      ((hF.tensor (hR.tensor hd)).joined (ha.tensor (hR.tensor hT)))),
    (hTA.grad.tensor hd).joined ((hdA.tensor hdT).joined ((ha.tensor (hTA.tensor hd)).joined
      ((hF.tensor (hdA.tensor hd)).joined (ha.tensor (hdA.tensor hT))))),
    (hTA.tensor (hb.jet 2)).joined ((hA.tensor (hT.jet 2)).joined
      ((hA.tensor (ha.grad.tensor hT)).joined ((hA.tensor (ha.tensor hdT)).joined
        ((hA.tensor (hF.grad.tensor hd)).joined ((hA.tensor (hF.tensor (hb.jet 2))).joined
          ((hA.tensor (ha.tensor (ha.tensor hT))).joined
            (hA.tensor (ha.tensor (hF.tensor hd))))))))),
    (hA.tensor (hTA.tensor hd)).joined (((hA.tensor hA).tensor hdT).joined
      (((hA.tensor hA).tensor (ha.tensor hT)).joined ((hA.tensor hA).tensor (hF.tensor hd)))),
    (hTA.tensor hdA).joined ((hA.tensor hTA.grad).joined ((hA.tensor (ha.tensor hTA)).joined
      (hA.tensor (hF.tensor hdA))))⟩

end Slab

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ} {κ : Type*} [Fintype κ]

/-- The four kinds of products in `Δd^(m-1)w` at one exponent. -/
structure ProductRows (p : ℝ≥0∞) (G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞) : Prop where
  one : 1 ≤ p
  first : ∀ r s, r + s + 1 ≤ m → Small p G fun z => jetLength r firstX z * jetLength (s + 1) allZ z
  second : ∀ r s, r + s + 1 ≤ m → Small p G fun z => jetLength r allZ z * jetLength s allZ z
  third : ∀ r s t, r + s + t + 1 ≤ m → Small p G fun z =>
    jetLength r allZ z * (jetLength s firstX z * jetLength t bothH z)
  fourth : ∀ r s t k, r + s + t + k + 1 ≤ m → Small p G fun z =>
    jetLength r firstX z * (jetLength s firstX z * (jetLength t bothH z * jetLength k bothH z))

namespace ProductRows

open Slot

variable {p : ℝ≥0∞} {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞} (R : ProductRows p G) {i : ℕ}
  (hi : i + 1 ≤ m) {κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₄]
  {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₁ → ℝ}
  {V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₂ → ℝ}
  {W : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₃ → ℝ}
  {W' : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₄ → ℝ}
include R hi

/-! ### Products of arrays of given types -/

theorem XD (hU : Below 0 U firstX) (hV : Below 1 V allZ) : Small p G fun z =>
    1 * jetLength i (fun x => tensorField (U x) (V x)) z :=
  Small.two R.one hU hV fun r s h => (R.first r s (by omega)).congr fun z => one_mul _

theorem DX (hU : Below 1 U allZ) (hV : Below 0 V firstX) : Small p G fun z =>
    1 * jetLength i (fun x => tensorField (U x) (V x)) z :=
  Small.two R.one hU hV fun r s h => (R.first s r (by omega)).congr fun z =>
    (one_mul _).trans (mul_comm _ _)

theorem ZZ (hU : Below 0 U allZ) (hV : Below 0 V allZ) : Small p G fun z =>
    1 * jetLength i (fun x => tensorField (U x) (V x)) z :=
  Small.two R.one hU hV fun r s h => (R.second r s (by omega)).congr fun z => one_mul _

theorem XZH (hU : Below 0 U firstX) (hV : Below 0 V allZ) (hW : Below 0 W bothH) :
    Small p G fun z =>
      1 * jetLength i (fun x => tensorField (U x) (tensorField (V x) (W x))) z :=
  Small.three R.one hU hV hW fun r s t h => (R.third s r t (by omega)).congr fun z =>
    (one_mul _).trans (mul_left_comm _ _ _)

theorem XHZ (hU : Below 0 U firstX) (hV : Below 0 V bothH) (hW : Below 0 W allZ) :
    Small p G fun z =>
      1 * jetLength i (fun x => tensorField (U x) (tensorField (V x) (W x))) z :=
  Small.three R.one hU hV hW fun r s t h => (R.third t r s (by omega)).congr fun z =>
    (one_mul _).trans ((mul_assoc _ _ _).symm.trans (mul_comm _ _))

theorem HZX (hU : Below 0 U bothH) (hV : Below 0 V allZ) (hW : Below 0 W firstX) :
    Small p G fun z =>
      1 * jetLength i (fun x => tensorField (U x) (tensorField (V x) (W x))) z :=
  Small.three R.one hU hV hW fun r s t h => (R.third s t r (by omega)).congr fun z =>
    (one_mul _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))

theorem XXHH (hU : Below 0 U firstX) (hV : Below 0 V firstX) (hW : Below 0 W bothH)
    (hW' : Below 0 W' bothH) : Small p G fun z =>
      1 * jetLength i (fun x => tensorField (U x) (tensorField (V x)
        (tensorField (W x) (W' x)))) z :=
  Small.four R.one hU hV hW hW' fun r s t k h => (R.fourth r s t k (by omega)).congr fun z =>
    one_mul _

omit hi in
/-- Products with a nested square of the type `X`. -/
theorem nested (hU : Below 0 U firstX) (hV : Below 0 V firstX)
    (hW : ∀ x, SmoothArray x.I (W x))
    (h : ∀ r s t, r + s + t = i → Small p G fun z =>
      jetLength r firstX z * jetLength s firstX z * jetLength t W z) : Small p G fun z =>
        1 * jetLength i (fun x => tensorField (tensorField (U x) (V x)) (W x)) z := by
  refine Small.two R.one (.refl fun x => (hU.smooth x).tensor (hV.smooth x)) (.refl hW)
    fun r t hr => ?_
  have h' := Small.two R.one (i := r) (f := jetLength t W) hU hV fun r' s hs =>
    (h r' s t (by omega)).congr fun z => mul_comm _ _
  exact h'.congr fun z => (one_mul _).trans (mul_comm _ _)

theorem nested_Z (hU : Below 0 U firstX) (hV : Below 0 V firstX) (hW : Below 0 W allZ) :
    Small p G fun z =>
      1 * jetLength i (fun x => tensorField (tensorField (U x) (V x)) (W x)) z :=
  R.nested hU hV hW.smooth fun r s t h =>
    Small.below (f := fun z => jetLength r firstX z * jetLength s firstX z) hW
      ((R.third t r s (by omega)).mono (.trans (.of_le fun z => (mul_comm _ _).le)
        ((Dominated.refl _).mul ((Dominated.refl _).mul (X_H.le s)))))

theorem nested_H (hU : Below 0 U firstX) (hV : Below 0 V firstX) (hW : Below 0 W bothH)
    (hW' : Below 0 W' bothH) : Small p G fun z =>
      1 * jetLength i (fun x => tensorField (tensorField (U x) (V x))
        (tensorField (W x) (W' x))) z :=
  R.nested hU hV (fun x => (hW.smooth x).tensor (hW'.smooth x)) fun r s t h =>
    Small.two R.one (f := fun z => jetLength r firstX z * jetLength s firstX z) hW hW'
      fun t' k ht => (R.fourth r s t' k (by omega)).congr fun z => mul_assoc _ _ _

/-! ### The rows of the table for `T(ΔE₀)` -/

theorem row_one : Small p G fun z =>
    1 * jetLength i (fun x => TimeSource.tableOne x.C x.B.B) z :=
  Small.joined R.one (R.DX hi (grad_Z R_Z) dB_X) (Small.joined R.one (R.ZZ hi R_Z dTB_Z)
    (Small.joined R.one (R.HZX hi full_H R_Z dB_X) (R.XZH hi a_X R_Z TB_H)))

theorem row_two : Small p G fun z =>
    1 * jetLength i (fun x => TimeSource.tableTwo x.C x.B.B) z :=
  Small.joined R.one (R.DX hi (grad_Z TA_Z) dB_X) (Small.joined R.one (R.ZZ hi dA_Z dTB_Z)
    (Small.joined R.one (R.XZH hi a_X TA_Z (dB_X.trans X_H)) (Small.joined R.one
      (R.HZX hi full_H dA_Z dB_X) (R.XZH hi a_X dA_Z TB_H))))

set_option synthInstance.maxSize 1024 in
theorem row_three : Small p G fun z =>
    1 * jetLength i (fun x => TimeSource.tableThree x.C x.B.B) z :=
  Small.joined R.one (R.ZZ hi TA_Z ddB_Z) (Small.joined R.one (R.XD hi A_X (jet_H TB_H))
    (Small.joined R.one (R.XZH hi A_X (grad_H (a_X.trans X_H)) TB_H) (Small.joined R.one
      (R.XHZ hi A_X (a_X.trans X_H) dTB_Z) (Small.joined R.one
        (R.XZH hi A_X (grad_H full_H) (dB_X.trans X_H)) (Small.joined R.one
          (R.XHZ hi A_X full_H ddB_Z) (Small.joined R.one
            (R.XXHH hi A_X a_X (a_X.trans X_H) TB_H)
            (R.XXHH hi A_X a_X full_H (dB_X.trans X_H))))))))

theorem row_four : Small p G fun z =>
    1 * jetLength i (fun x => TimeSource.tableFour x.C x.B.B) z :=
  Small.joined R.one (R.XZH hi A_X TA_Z (dB_X.trans X_H)) (Small.joined R.one
    (R.nested_Z hi A_X A_X dTB_Z) (Small.joined R.one
      (R.nested_H hi A_X A_X (a_X.trans X_H) TB_H)
      (R.nested_H hi A_X A_X full_H (dB_X.trans X_H))))

theorem row_five : Small p G fun z => 1 * jetLength i (fun x => TimeSource.tableFive x.C) z :=
  Small.joined R.one (R.ZZ hi TA_Z dA_Z) (Small.joined R.one (R.XD hi A_X (grad_Z TA_Z))
    (Small.joined R.one (R.XHZ hi A_X (a_X.trans X_H) TA_Z) (R.XHZ hi A_X full_H dA_Z)))

/-! ### The terms with the unknown -/

omit hi in
/-- `X dw` -/
theorem gradient_term (r s : ℕ) (h : r + s + 1 ≤ m) : Small p G fun z =>
    jetLength r firstX z * jetLength (s + 1) errorTime z :=
  errorTime_succ R.one (R.first r s h) fun r' s' h' =>
    (R.third r' r s' (by omega)).congr fun z => mul_left_comm _ _ _

omit hi in
/-- `X² w` -/
theorem square_term (r s t : ℕ) (h : r + s + t + 1 ≤ m) : Small p G fun z =>
    jetLength r firstX z * jetLength s firstX z * jetLength t errorTime z := by
  refine errorTime_small R.one ((R.third t r s (by omega)).mono (.trans (.of_le fun z =>
    (mul_comm _ _).le) ((Dominated.refl _).mul ((Dominated.refl _).mul (X_H.le s)))))
      fun a b h' => ?_
  refine (R.fourth r s a b (by omega)).mono (.trans (.of_le fun z => (mul_assoc _ _ _).le) ?_)
  exact (Dominated.refl _).mul ((Dominated.refl _).mul ((X_H.le a).mul (.refl _)))

theorem commutator_row : Small p G fun z =>
    1 * jetLength i (fun x => commutatorList x.C x.E₀ x.errorTime) z := by
  have hE := E₀_X.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m).trans X_H
  refine Small.joined R.one (R.XD hi k_X (jet_H hE)) (Small.joined R.one
    (R.XHZ hi k_X (A_X.trans X_H) (grad_H hE)) (Small.joined R.one ?_ (Small.joined R.one ?_
      (R.XHZ hi k_X (a_X.trans X_H) (grad_H hE)))))
  · refine Small.two R.one a_X (.refl fun x => x.smooth_errorTime.grad) fun r s h => ?_
    refine (R.gradient_term r s (by omega)).congr fun z => (one_mul _).trans ?_
    exact congrArg (jetLength r firstX z * ·) (congrFun (jetLength_grad s errorTime) z)
  · exact Small.three R.one k_X k_X (.refl fun x => x.smooth_errorTime) fun r s t h =>
      (R.square_term r s t (by omega)).congr fun z => (one_mul _).trans (mul_assoc _ _ _).symm

set_option maxRecDepth 2000 in
/-- The jets of `Δw` below the order `m`. -/
theorem source_row : Small p G (jetLength i fun x => lapField x.C x.errorTime) := by
  obtain ⟨_,_,_,_,_,_,_,Ψ₁,Ψ₂,Ψ₃,Ψ₄,Ψ₅,hΨ⟩ := temporal_remainder_source.{u₁,u₂,u₃}
  have he : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => lapField x.C x.errorTime) = fun x q =>
      Ψ₁ (TimeSource.tableOne x.C x.B.B q) + Ψ₂ (TimeSource.tableTwo x.C x.B.B q) +
        Ψ₃ (TimeSource.tableThree x.C x.B.B q) + Ψ₄ (TimeSource.tableFour x.C x.B.B q) +
          Ψ₅ (TimeSource.tableFive x.C q) +
            commutatorSum (commutatorList x.C x.E₀ x.errorTime q) := by
    funext x q
    have hJ : Long x.J := ⟨x.K.left,x.K.subset (left_mem_Icc.mpr x.K.le),x.K.right,
      x.K.subset (right_mem_Icc.mpr x.K.le),x.datum.long⟩
    have h := hΨ x.C x.h.vacuum x.h.coulomb x.B.smooth
      (fun l u v p => x.datum.lap_potential l u v (x.h.values hJ p)) q
    rw [commutator_list x.C x.h.vacuum x.smooth_E₀ q,h.2.2.2.2.2.2.2.2]
  have hs (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := tables_smooth x.C x.B.smooth
  have hc (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :=
    commutatorList_smooth x.C x.smooth_E₀ x.smooth_errorTime
  have s₁ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := linear_smooth Ψ₁ (hs x).1
  have s₂ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :=
    smooth_plus (s₁ x) (linear_smooth Ψ₂ (hs x).2.1)
  have s₃ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :=
    smooth_plus (s₂ x) (linear_smooth Ψ₃ (hs x).2.2.1)
  have s₄ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :=
    smooth_plus (s₃ x) (linear_smooth Ψ₄ (hs x).2.2.2.1)
  have s₅ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :=
    smooth_plus (s₄ x) (linear_smooth Ψ₅ (hs x).2.2.2.2)
  rw [he]
  have h₁ := Small.linear (fun x => (hs x).1) Ψ₁ (R.row_one hi)
  have h₂ := Small.linear (fun x => (hs x).2.1) Ψ₂ (R.row_two hi)
  have h₃ := Small.linear (fun x => (hs x).2.2.1) Ψ₃ (R.row_three hi)
  have h₄ := Small.linear (fun x => (hs x).2.2.2.1) Ψ₄ (R.row_four hi)
  have h₅ := Small.linear (fun x => (hs x).2.2.2.2) Ψ₅ (R.row_five hi)
  have h₆ := Small.linear hc commutatorSum (R.commutator_row hi)
  have k₂ := Small.plus R.one s₁ (fun x => linear_smooth Ψ₂ (hs x).2.1) h₁ h₂
  have k₃ := Small.plus R.one s₂ (fun x => linear_smooth Ψ₃ (hs x).2.2.1) k₂ h₃
  have k₄ := Small.plus R.one s₃ (fun x => linear_smooth Ψ₄ (hs x).2.2.2.1) k₃ h₄
  have k₅ := Small.plus R.one s₄ (fun x => linear_smooth Ψ₅ (hs x).2.2.2.2) k₄ h₅
  exact Small.bare (Small.plus R.one s₅ (fun x => linear_smooth commutatorSum (hc x)) k₅ h₆)

/-- **The Laplacian of the jets of `w`.** -/
theorem laplacian_small :
    Small p G (length fun x => lapField x.C (jet x.C i x.errorTime)) := by
  obtain ⟨c,hc,h⟩ := laplacian_jet.{u₁,u₂,u₃,0,u₄} (Fin 3 × Fin 4 × Fin 4) i
  have hr : length (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
      lapField x.C (jet x.C i x.errorTime)) ≲ fun z =>
        jetLength i (fun x => lapField x.C x.errorTime) z +
          (quadratic i (fun x => x.A) (fun x => grad x.C x.errorTime) z +
            cubicSum i (fun x => x.A) (fun x => x.A) errorTime z) := .of_real c fun z => by
    obtain ⟨x,y⟩ := z
    rw [jetLength_eq,quadratic_eq,cubicSum_eq,← ENNReal.ofReal_add (leibniz_nonneg _ _ _ _ _)
      (cubic_nonneg _ _ _ _ _ _),← ENNReal.ofReal_add (arrayNorm_nonneg _)
        (add_nonneg (leibniz_nonneg _ _ _ _ _) (cubic_nonneg _ _ _ _ _ _)),← ENNReal.ofReal_mul hc]
    exact (Real.enorm_of_nonneg (arrayNorm_nonneg _)).trans_le
      (ENNReal.ofReal_le_ofReal (h x.C x.level x.smooth_errorTime y))
  refine Small.mono ((R.source_row hi).add R.one (Small.add R.one ?_ ?_)) hr
  · refine Small.sum R.one _ fun e he => ?_
    have he := Finset.mem_antidiagonal.mp he
    refine (R.gradient_term e.1 e.2 (by omega)).mono ((A_X.le e.1).mul (.of_le fun z => ?_))
    exact (congrFun (jetLength_grad e.2 errorTime) z).le
  · refine Small.sum R.one _ fun e he => Small.sum R.one _ fun e' he' => ?_
    have he := Finset.mem_antidiagonal.mp he
    have he' := Finset.mem_antidiagonal.mp he'
    exact (R.square_term e.1 e'.1 e'.2 (by omega)).mono
      (((A_X.le e.1).mul (A_X.le e'.1)).mul (.refl _))

end ProductRows

end SpatialLeaf

end Curvature.Recovery
