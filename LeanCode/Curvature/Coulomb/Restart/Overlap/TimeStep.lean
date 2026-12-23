import Curvature.Coulomb.InitialFrame.Rotation
import Curvature.Coulomb.Restart.Intrinsic.Array
import Curvature.Coulomb.Restart.Overlap.Prior
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The rotation from the Fermi frame to the old frame

For Corollary `st:coulomb-restart:smooth-family:overlap`. The matrix `U_{ab} = g(E_a,e_b)` is
orthogonal, equals the identity at the initial time and satisfies `∂_tU = nU(A₀)_rot`. For
`0 < n ≤ 1` this gives `|U(t,x) - 1| ≤ ∫_{s₀}^t |A₀(τ,x)| dτ`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Overlap

open Connection (Mat rot)
open Connection.Temporal (SlabFrame shapeTrace)
open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The rotational block of a matrix has at most the norm of the matrix. -/
theorem norm_rot_le (B : Mat) : ‖rot B‖ ≤ ‖B‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (norm_nonneg _) _) ?_ (by norm_num)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Restart.rotational_part B

variable {J K : Time.Domain} {P : SlabMetric J} {hK : K.carrier ⊆ J.carrier}
    {E e : Fin 3 → Event → X}

/-- The matrix `U_{ab} = g(E_a,e_b)`. -/
def transition (P : SlabMetric J) (E e : Fin 3 → Event → X) (z : Event) : Mat₃ :=
  Matrix.of fun a b => P.h z (E a z) (e b z)

section Derivative

variable (hE : ∀ i, Slab.Smooth J.carrier (E i)) (hF : ∀ i, Leaf.Fermi P (Leaf.lift (E i)))
    (he : SlabFrame (shorter P hK) e) (hm : ∀ p ∈ (shorter P hK).slab,
      shapeTrace (shorter P hK) p = 0)

/-- The rotational entries of the temporal connection of the old frame. -/
theorem temporal_rot (q : K × X) (a b : Fin 3) : rot ((he.setting hm).temporalA q) a b =
    Terminal.temporalEntry (shorter P hK) e a.succ b.succ (incl q) := by
  rw [← Terminal.temporal_setting he hm q]
  exact (one_mul _).symm.trans (congrArg (· * _) (Connection.sign_succ a).symm)

include hE hF

/-- The equation `∂_tU = nU(A₀)_rot`. -/
theorem transition_matrix (r : K) (x : X) : HasDerivWithinAt (fun t => transition P E e (t,x))
    (P.n (r.val,x) • (transition P E e (r.val,x) * rot ((he.setting hm).temporalA (r,x))))
      K.carrier r.val := by
  have h : HasDerivWithinAt (fun t (a b : Fin 3) => P.h (t,x) (E a (t,x)) (e b (t,x)))
      (fun a b => P.n (r.val,x) * ∑ c, P.h (r.val,x) (E a (r.val,x)) (e c (r.val,x)) *
        Terminal.temporalEntry (shorter P hK) e c.succ b.succ (r.val,x)) K.carrier r.val :=
    hasDerivWithinAt_pi.mpr fun a => hasDerivWithinAt_pi.mpr fun b =>
      transition_deriv hE hF he r x a b
  refine (linear_hasDeriv (Matrix.ofLinearEquiv ℝ : (Fin 3 → Fin 3 → ℝ) ≃ₗ[ℝ] Mat₃).toLinearMap
    h).congr_deriv ?_
  ext a b
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  refine congrArg (P.n (r.val,x) * ·) (Finset.sum_congr rfl fun c _ => ?_)
  exact congrArg (P.h (r.val,x) (E a (r.val,x)) (e c (r.val,x)) * ·)
    (temporal_rot he hm (r,x) c b).symm

end Derivative

section Clamp

variable {a s t : ℝ} (hK' : K.carrier = Ico a s) (ht : t ∈ Ico a s)

/-- The nearest point of `[a,t]` as a time before `s`. -/
def clamp (u : ℝ) : K :=
  ⟨projIcc a t ht.1 u, hK' ▸ ⟨(projIcc a t ht.1 u).2.1, (projIcc a t ht.1 u).2.2.trans_lt ht.2⟩⟩

theorem clamp_continuous : Continuous (clamp hK' ht) :=
  (continuous_subtype_val.comp continuous_projIcc).subtype_mk _

theorem clamp_val {u : ℝ} (hu : u ∈ Icc a t) : (clamp hK' ht u).val = u :=
  congrArg Subtype.val (projIcc_of_mem ht.1 hu)

end Clamp

section Estimate

variable {a s t : ℝ} (hK' : K.carrier = Ico a s) (ht : t ∈ Ico a s)
    (hE : ∀ i, Slab.Smooth J.carrier (E i)) (hF : ∀ i, Leaf.Fermi P (Leaf.lift (E i)))
    (he : SlabFrame (shorter P hK) e) (hm : ∀ p ∈ (shorter P hK).slab,
      shapeTrace (shorter P hK) p = 0)

/-- The temporal connection of the old frame is continuous. -/
theorem temporal_continuous : Continuous (he.setting hm).temporalA :=
  continuous_matrix fun i j => (Coarea.scalar_contMDiff ((he.setting hm).smooth_A 0 i j)).continuous

variable (ho : ∀ r ∈ K.carrier, ∀ x,
      (transition P E e (r,x)).transpose * transition P E e (r,x) = 1)
    (hi : ∀ x, transition P E e (a,x) = 1)
    (hn : ∀ r ∈ K.carrier, ∀ x, 0 < P.n (r,x) ∧ P.n (r,x) ≤ 1)
include hE hF ho hi hn

/-- The estimate `|U(t,x) - 1| ≤ ∫_{s₀}^t |A₀(τ,x)| dτ`. -/
theorem transition_le (x : X) : ‖transition P E e (t,x) - 1‖ ≤
    ∫ u in a..t, ‖(he.setting hm).temporalA (clamp hK' ht u, x)‖ := by
  let β : ℝ → ℝ := fun u => ‖(he.setting hm).temporalA (clamp hK' ht u, x)‖
  have hβ : Continuous β := ((temporal_continuous he hm).comp
    ((clamp_continuous hK' ht).prodMk continuous_const)).norm
  have hs : Icc a t ⊆ K.carrier := hK' ▸ Icc_subset_Ico_right ht.2
  have hd (u : ℝ) (hu : u ∈ Icc a t) := transition_matrix hE hF he hm ⟨u, hs hu⟩ x
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := a) (b := t)
    (f := fun u => transition P E e (u,x) - 1)
    (f' := fun u => P.n (u,x) • (transition P E e (u,x) *
      rot ((he.setting hm).temporalA (clamp hK' ht u, x))))
    (B := fun u => ∫ v in a..u, β v) (B' := β)
    (fun u hu => ((hd u hu).continuousWithinAt.mono hs).sub continuousWithinAt_const)
    (fun u hu => ?_) ?_ (fun u => (hβ.integral_hasStrictDerivAt a u).hasDerivAt) (fun u hu => ?_)
    ⟨ht.1, le_rfl⟩
  · have hu' := Ico_subset_Icc_self hu
    have hc : clamp hK' ht u = ⟨u, hs hu'⟩ := Subtype.ext (clamp_val hK' ht hu')
    have hN : K.carrier ∈ 𝓝[Ici u] u := by
      rw [hK']
      exact Ico_mem_nhdsGE_of_mem ⟨hu.1, hu.2.trans ht.2⟩
    rw [hc]
    exact ((hd u hu').sub_const 1).mono_of_mem_nhdsWithin hN
  · change ‖transition P E e (a,x) - 1‖ ≤ ∫ v in a..a, β v
    rw [hi, sub_self, norm_zero, intervalIntegral.integral_same]
  · have hu' := hs (Ico_subset_Icc_self hu)
    obtain ⟨h₁, h₂⟩ := hn u hu' x
    rw [norm_smul, InitialFrame.norm_rotation_mul (ho u hu' x), Real.norm_of_nonneg h₁.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₂).trans (norm_rot_le _)

end Estimate

end Curvature.Coulomb.Overlap
