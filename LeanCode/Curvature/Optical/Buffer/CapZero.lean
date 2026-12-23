import Curvature.Optical.PreparedInitial.Seed

/-!
# The cap fields at size zero

For `st:fm093-2:prepared-buffer` (2). When the size of the cap input vanishes, both the joined
physical pair and the auxiliary pair are `(I,0)` in the normalized labels. The metrics are `I` by
the supremum bound. The second form of the physical pair then vanishes by the Hamiltonian
constraint.
-/

open Set Matrix MeasureTheory
open scoped ContDiff ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Buffer

open Extension.Classical (normKsq scalarCurvature christoffel)
open Initial.Annulus (CutoffInput)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

private theorem flat_curvature {d : Extension.Classical.Partial}
    (hd : ∀ (i : Extension.Classical.Spatial) (a : ℝ) x, d i (fun _ => a) x = 0) (x) :
    scalarCurvature d (fun _ => 1) x = 0 := by
  have h (a i j) : christoffel d (fun _ => 1) a i j = fun _ => 0 := by
    funext y
    simp [christoffel,hd]
  simp [scalarCurvature,h,hd]

private theorem flat_square (k : Extension.Classical.X → Extension.Classical.Matrix3) (x) :
    normKsq (fun _ => 1) k x = ∑ i, ∑ j, k x i j^2 := by
  simp only [normKsq,inv_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [Matrix.one_apply_ne ha.symm]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Matrix.one_apply_ne hb.symm]) (by simp)]
  simp [sq]

/-- At size zero the joined pair and the auxiliary pair are `(I,0)`. -/
theorem cap_zero (P : PreparedInitial.Seed.Choices p) (D : CutoffInput p)
    (hz : D.d.η.toReal = 0) :
    D.h = (fun _ => 1) ∧ D.l = (fun _ => 0) ∧ D.g = (fun _ => 1) ∧ D.k = fun _ => 0 := by
  have hc := P.strip.normalized D
  have hh : D.h = fun _ => 1 := by
    have h := hc.low
    rw [hz,mul_zero] at h
    have hs : Initial.Annulus.Preparation.sup D.h ≤ ENNReal.ofReal 0 :=
      (le_self_add.trans (le_self_add.trans le_self_add)).trans h
    exact funext fun x => sub_eq_zero.mp (norm_le_zero_iff.mp
      (Initial.Annulus.Preparation.sup_bound hc.smooth.1 le_rfl hs x))
  refine ⟨hh,funext fun x => ?_,Initial.Strip.zero hc hz⟩
  have h := (hc.physical x).2.2
  rw [hh,flat_curvature (fun i a x => ?_),flat_square] at h
  · ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (D.l x i j)).mp h.symm i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (D.l x i j)).mp h1 j
      (Finset.mem_univ _)
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  · simp [Extension.Radial.partial₁]

end Curvature.Optical.Buffer
