import Curvature.Wave.SobolevEnergy.Spatial

/-!
# Slice energy with a spatial operator

`st:wave:sobolev-energy`. The two realizations of the optional operator
agree in the physical space. Symmetry is needed only on that space.
No coercivity assumption is needed to differentiate the energy.
-/

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Wave
set_option maxHeartbeats 650000
open Sobolev

variable {d q : ℕ} {T : ℝ} {a a' : ℝ → Coeff d q}
    {b b' : Fin d → ℝ → Coeff d q} {P : L d q →L[ℝ] L d q}
    {R : H d q 1 →L[ℝ] H d q 1} {u : ℝ → H d q 1} {v g : ℝ → L d q}

def sliceEnergy (a : ℝ → Coeff d q) (u : ℝ → H d q 1) (t : ℝ) :=
  (1/2 : ℝ) * ⟪multiply (a t) (value (u t)), value (u t)⟫

private theorem apply_deriv {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {c : ℝ → F} {w : F} {t : ℝ}
    (M : F →L[ℝ] G) (h : HasDerivWithinAt c w (Icc 0 T) t) :
    HasDerivWithinAt (fun s => M (c s)) (M w) (Icc 0 T) t :=
  M.hasFDerivAt.comp_hasDerivWithinAt t h

private theorem combine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z p : E) (w : Fin d → E) (c : Fin d → ℝ)
    (he : ⟪y,x⟫ = ⟪z,x⟫ + ⟪∑ j, w j,p⟫)
    (h : ∀ j, 2 * ⟪w j,p⟫ + c j = 0) :
    ⟪z,x⟫ = ⟪y,x⟫ + 1/2 * ∑ j, c j := by
  have hh (j) : 1/2 * c j = -⟪w j,p⟫ := by linarith only [h j]
  rw [he, sum_inner, Finset.mul_sum]
  simp only [hh, Finset.sum_neg_distrib, add_neg_cancel_right]

private theorem energy_derivative (ha : ContinuousOn a' (Icc 0 T))
    (hdt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => a s x) (a' t x) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hs : ∀ x, IsSelfAdjoint (a t x))
    (hu : HasDerivWithinAt (fun s => value (u s)) (v t) (Icc 0 T) t) :
    HasDerivWithinAt (sliceEnergy a u)
      (⟪multiply (a t) (v t), value (u t)⟫ +
        (1/2 : ℝ) * ⟪multiply (a' t) (value (u t)), value (u t)⟫) (Icc 0 T) t := by
  have hd := hasDerivWithinAt_bounded (convex_Icc 0 T) ha hdt ht
  have hm : HasDerivWithinAt (fun s => multiply (a s)) (multiply (a' t)) (Icc 0 T) t :=
    apply_deriv (F := Coeff d q) (G := L d q →L[ℝ] L d q) multiply hd
  have h := (((hm.clm_apply hu).inner ℝ hu).const_mul (1/2 : ℝ))
  rw [inner_add_left, multiply_symmetric hs (value (u t)) (v t),
    ← real_inner_comm (value (u t)) (multiply (a t) (v t))] at h
  have he (r s : ℝ) : 1/2 * (r + (s + r)) = r + 1/2*s := by ring
  rw [he] at h
  exact h

private theorem source_pairing (hp : IsSelfAdjoint P)
    (hr : ∀ w, value (R w) = P (value w)) (t : ℝ)
    (hs : ∀ j x, IsSelfAdjoint (b j t x))
    (hx : ∀ j x, HasLineDerivAt ℝ (b j t) (b' j t x) x (axis j))
    (heq : multiply (a t) (v t) +
      P (∑ j, multiply (b j t) (weakD j (R (u t)))) = g t) :
    ⟪multiply (a t) (v t), value (u t)⟫ =
      ⟪g t, value (u t)⟫ +
        (1/2 : ℝ) * ∑ j, ⟪multiply (b' j t) (P (value (u t))), P (value (u t))⟫ := by
  have hs' (z w : L d q) : ⟪P z, w⟫ = ⟪z, P w⟫ := hp.isSymmetric _ _
  refine combine (value (u t)) (g t) (multiply (a t) (v t)) (P (value (u t)))
    (fun j => multiply (b j t) (weakD j (R (u t))))
    (fun j => ⟪multiply (b' j t) (P (value (u t))), P (value (u t))⟫) ?_ ?_
  · rw [← heq, inner_add_left, hs']
  · intro j
    rw [← hr]
    exact spatial_pairing (hs j) (hx j) (R (u t))

/-- The asserted C¹ identity on the closed interval. The fields and
partials are bounded continuous functions of space. The time derivative
of the leading coefficient is continuous in the supremum norm. The
spatial coefficients only need their indicated line derivatives. -/
theorem sobolev_energy (hT : 0 < T)
    (ha : ContinuousOn a' (Icc 0 T))
    (hdt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => a s x) (a' t x) (Icc 0 T) t)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, IsSelfAdjoint (a t x))
    (hb : ∀ t ∈ Icc 0 T, ∀ j x, IsSelfAdjoint (b j t x))
    (hx : ∀ t ∈ Icc 0 T, ∀ j x, HasLineDerivAt ℝ (b j t) (b' j t x) x (axis j))
    (hp : IsSelfAdjoint P) (hr : ∀ w, value (R w) = P (value w))
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => value (u s)) (v t) (Icc 0 T) t)
    (heq : ∀ t ∈ Icc 0 T, multiply (a t) (v t) +
      P (∑ j, multiply (b j t) (weakD j (R (u t)))) = g t) :
    ContDiffOn ℝ 1 (sliceEnergy a u) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (sliceEnergy a u)
      (⟪g t, value (u t)⟫ + (1/2 : ℝ) * ⟪multiply (a' t) (value (u t)), value (u t)⟫ +
        (1/2 : ℝ) * ∑ j, ⟪multiply (b' j t) (P (value (u t))), P (value (u t))⟫)
      (Icc 0 T) t := by
  have hd' := fun t ht => energy_derivative (u := u) (v := v) ha hdt ht (hs t ht) (hd t ht)
  constructor
  · have hc : ContinuousOn a (Icc 0 T) :=
      fun _ ht => (hasDerivWithinAt_bounded (convex_Icc 0 T) ha hdt ht).continuousWithinAt
    have hu' : ContinuousOn (fun s => value (u s)) (Icc 0 T) := (value (d := d) (q := q)).continuous.comp_continuousOn hu
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mpr
      ⟨fun t ht => (hd' t ht).differentiableWithinAt, ?_⟩
    refine ContinuousOn.congr (f := fun t => ⟪multiply (a t) (v t), value (u t)⟫ +
        (1/2 : ℝ) * ⟪multiply (a' t) (value (u t)), value (u t)⟫) ?_
      (fun t ht => (hd' t ht).derivWithin (uniqueDiffOn_Icc hT t ht))
    exact ((((multiply (d := d) (q := q)).continuous.comp_continuousOn hc).clm_apply hv).inner hu').add
      (continuousOn_const.mul ((((multiply (d := d) (q := q)).continuous.comp_continuousOn ha).clm_apply hu').inner hu'))
  · intro t ht
    have h := hd' t ht
    rw [source_pairing (a := a) (v := v) (u := u) (g := g) hp hr t (hb t ht) (hx t ht) (heq t ht), add_right_comm] at h
    exact h

private theorem correction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (B : Fin d → E →L[ℝ] E) (w : E) :
    (1/2 : ℝ) * ⟪A w, w⟫ + (1/2 : ℝ) * (∑ j, ⟪B j w, w⟫) =
      ⟪((1/2 : ℝ) • (A + ∑ j, B j)) w, w⟫ := by
  rw [smul_apply, add_apply, sum_apply, real_inner_smul_left, inner_add_left, sum_inner, mul_add]

/-- With the identity spatial operator, the two corrections pair against
the single coefficient obtained by taking half the total divergence. -/
theorem identity_correction (A : Coeff d q) (B : Fin d → Coeff d q) (w : L d q) :
    (1/2 : ℝ) * ⟪multiply A w, w⟫ + (1/2 : ℝ) * (∑ j, ⟪multiply (B j) w, w⟫) =
      ⟪multiply ((1/2 : ℝ) • (A + ∑ j, B j)) w, w⟫ := by
  rw [map_smul, map_add, map_sum]
  exact correction (multiply A) (fun j => multiply (B j)) w

end Curvature.Wave
