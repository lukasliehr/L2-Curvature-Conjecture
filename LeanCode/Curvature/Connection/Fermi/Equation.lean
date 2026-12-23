import Curvature.Coulomb.Data.FermiFrame
import Curvature.Coulomb.Data.Rotation

/-!
# The connection and the Fermi equation in a normal product

For Lemma `st:fd198-1:fermi-paths`. In a smooth normal product `-n²dt² + g(t)` over `J × ℝ³` with
`k_ij = -𝐠(D_i T,∂_j)` the time derivative of a coordinate field is
`D_t ∂_i = (∂_i n)T - n k_i^j ∂_j`. A spatial field satisfies the Fermi equation exactly when its
coefficients solve `V̇ = n g⁻¹ k V`, and then the pairings of two solutions are constant in time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Connection.Fermi

open Coulomb
open Coulomb.Leaf
open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Sobolev (axis)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {J : Time.Domain} (P : SlabMetric J)

/-- The mixed components `k_i^j = g^{jl} k_il`. -/
def mixedSecond (t : ℝ) (x : X) (i j : Fin 3) : ℝ :=
  ∑ l, (array P t x)⁻¹ j l * Leaf.secondArray P t x i l

/-- The components of `B ∂_i` are `n k_i^j`. -/
theorem B_axis (r : J) (x : X) (i : Fin 3) :
    B P r x (axis i) = P.n (r.val, x) • ∑ j, mixedSecond P r.val x i j • (axis j : X) := by
  have hc (j : Fin 3) : (B P r x (axis i)) j = P.n (r.val, x) * mixedSecond P r.val x i j := by
    have h := congrArg (fun M : Mat₃ => M j i) (B_matrix P r x)
    change (B P r x (axis i)) j = _ at h
    rw [h, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, mixedSecond]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [secondArray_apply, secondArray_apply, second_symm]
  conv_lhs => rw [← sum_axis (B P r x (axis i))]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hc, mul_smul]

/-- `D_t ∂_i = (∂_i n)T - n k_i^j ∂_j` for the Levi-Civita connection of the product. -/
theorem time_coordinate (q : J × X) (i : Fin 3) :
    P.lorentzian.toSmoothMetric.vectorDerivative (Leaf.constant (axis i)) q (timeField q) =
      fderiv ℝ (fun y : X => P.n (q.1.val, y)) q.2 (axis i) • Leaf.T P q -
        P.n (q.1.val, q.2) • ∑ j, mixedSecond P q.1.val q.2 i j • Leaf.constant (axis j) q := by
  obtain ⟨r, x⟩ := q
  change P.lorentzian.toSmoothMetric.vectorDerivative (Leaf.constant (axis i)) (slice r x)
    (timeField (slice r x)) = fderiv ℝ (fun y : X => P.n (r.val, y)) x (axis i) •
      Leaf.T P (slice r x) - P.n (r.val, x) • ∑ j, mixedSecond P r.val x i j •
        Leaf.constant (axis j) (slice r x)
  have hn := (P.n_pos (slab_mem P r x)).ne'
  have hT : dι (slice r x) (Leaf.T P (slice r x)) = P.T (r.val, x) := P.normal_eq (slice r x)
  have hd := derivative_T P r x (V := fun _ => axis i) (slab_const _) (dι_constant (axis i))
  rw [show derivWithin (fun _ : ℝ => (axis i : X)) J.carrier r.val = 0 from
    congrFun (derivWithin_const _ _) _, zero_sub, B_axis] at hd
  apply (incl_invertible (slice r x)).injective
  rw [timeField_eq P, map_smul, map_smul, hd, map_sub, map_smul, map_smul, hT, map_sum,
    lapse_space P r x]
  change P.n (r.val, x) • _ = _
  simp only [map_smul, dι_constant]
  have hs : ∑ j, mixedSecond P r.val x i j • (((0 : ℝ), (axis j : X)) : Event) =
      ((0 : ℝ), ∑ j, mixedSecond P r.val x i j • (axis j : X)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp
    · rw [Prod.snd_sum]
      rfl
  rw [hs, smul_add, smul_smul, add_comm, sub_eq_add_neg]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp
  · change P.n (r.val, x) • (P.n (r.val, x))⁻¹ • -(P.n (r.val, x) • _) = -(P.n (r.val, x) • _)
    rw [smul_inv_smul₀ hn]

variable {F : Fin 3 → Event → X}

/-- The equation `V̇ = BV` for the vectors of a Fermi frame. -/
theorem vector_equation (hF : ∀ i, Slab.Smooth J.carrier (F i))
    (hf : ∀ i, Leaf.Fermi P (lift (F i))) (r : J) (x : X) (i : Fin 3) :
    HasDerivWithinAt (fun u => F i (u, x)) (B P r x (F i (r.val, x))) J.carrier r.val := by
  have hd := (fermi_lift P (hF i)).mp (hf i) r x
  refine (SlabMetric.time_derivative (hF i) (slab_mem P r x)).congr_deriv (Eq.trans ?_ hd)
  exact (time_deriv P r x (hF i)).symm

/-- The matrix equation `Ḟ = n g⁻¹ k F`. -/
theorem frame_equation (hF : ∀ i, Slab.Smooth J.carrier (F i))
    (hf : ∀ i, Leaf.Fermi P (lift (F i))) (r : J) (x : X) :
    HasDerivWithinAt (fun u => frameArray fun i => F i (u, x))
      (Leaf.coefficient P r.val x * frameArray fun i => F i (r.val, x)) J.carrier r.val := by
  have hp : HasDerivWithinAt (fun u i => F i (u, x)) (fun i => B P r x (F i (r.val, x)))
      J.carrier r.val := hasDerivWithinAt_pi.mpr fun i => vector_equation P hF hf r x i
  refine (linear_hasDeriv frameLinear hp).congr_deriv ?_
  rw [coefficient_eq P r x]
  ext i a
  exact congrArg (fun v : X => v i)
    (column_mul (B P r x) (frameArray fun i => F i (r.val, x)) a).symm

/-- The pairings of a Fermi frame are constant in time. -/
theorem frame_orthonormal {s b : ℝ} (hJ : J.carrier = Icc s b)
    (hF : ∀ i, Slab.Smooth J.carrier (F i)) (hf : ∀ i, Leaf.Fermi P (lift (F i)))
    (h₀ : ∀ x i j, P.h (s, x) (F i (s, x)) (F j (s, x)) = if i = j then 1 else 0)
    {t : ℝ} (ht : t ∈ Icc s b) (x : X) (i j : Fin 3) :
    P.h (t, x) (F i (t, x)) (F j (t, x)) = if i = j then 1 else 0 := by
  have hd (u : ℝ) (hu : u ∈ Icc s b) :
      HasDerivWithinAt (fun u => P.h (u, x) (F i (u, x)) (F j (u, x))) 0 (Icc s b) u := by
    have h := pairing_time P ⟨u, hJ ▸ hu⟩ x (vector_equation P hF hf ⟨u, hJ ▸ hu⟩ x i)
      (vector_equation P hF hf ⟨u, hJ ▸ hu⟩ x j)
    exact h.mono hJ.ge
  exact (constant_of_has_deriv_right_zero (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)) t ht).trans (h₀ x i j)

end Curvature.Connection.Fermi
