import Curvature.Registration.Scalar.Flow.Basic

/-!
# Transport along varying vectors and the terminal differential

Differentiate the evaluation map to recover the term from the derivative
of the vector along the line. At the top time the real velocity is the
one-sided derivative in the increasing time direction. The terminal
spatial data give the other three columns.

See `sc:registration:scalar-existence`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)

variable {T : ℝ} {D : Set X} {n : Domain → ℝ} {Γ : Domain → Domain →L[ℝ] Domain}
    {A : Target → Target} {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    (h : Coefficients T D n Γ A B)

variable {I : Set ℝ} {x : X} {t : ℝ} {z : ℝ → State}

theorem first_derivative
    (hd : HasDerivWithinAt z (rhs n Γ A B (t,x) (z t)) I t) :
    HasDerivWithinAt (fun s => (z s).1) (velocity n A (t,x) (z t)) I t :=
  (ContinuousLinearMap.fst ℝ Target Lin).hasFDerivAt.comp_hasDerivWithinAt t hd

theorem second_derivative
    (hd : HasDerivWithinAt z (rhs n Γ A B (t,x) (z t)) I t) :
    HasDerivWithinAt (fun s => (z s).2)
      ((z t).2.comp (Γ (t,x)) - (B (z t).1 (velocity n A (t,x) (z t))).comp (z t).2) I t :=
  (ContinuousLinearMap.snd ℝ Target Lin).hasFDerivAt.comp_hasDerivWithinAt t hd

theorem along_vector {u : ℝ → Domain} {u' : Domain}
    (hd : HasDerivWithinAt z (rhs n Γ A B (t,x) (z t)) I t)
    (hu : HasDerivWithinAt u u' I t) :
    HasDerivWithinAt (fun s => (z s).2 (u s))
      ((z t).2 (u' + Γ (t,x) (u t)) -
        B (z t).1 (velocity n A (t,x) (z t)) ((z t).2 (u t))) I t := by
  have H := (second_derivative hd).clm_apply hu
  rw [map_add,add_sub_assoc,add_comm]
  exact H

theorem from_vectors {Y : ℝ → Target} {L : ℝ → Lin} {v : Target}
    (hu : UniqueDiffWithinAt ℝ I t) (hL : DifferentiableWithinAt ℝ L I t)
    (hd : ∀ u, HasDerivWithinAt (fun s => L s u)
      (L t (Γ (t,x) u) - B (Y t) v (L t u)) I t) :
    HasDerivWithinAt L ((L t).comp (Γ (t,x)) - (B (Y t) v).comp (L t)) I t := by
  have he : derivWithin L I t = (L t).comp (Γ (t,x)) - (B (Y t) v).comp (L t) := by
    apply ContinuousLinearMap.ext
    intro u
    have H := hL.hasDerivWithinAt.clm_apply (hasDerivWithinAt_const t I u)
    rw [map_zero,add_zero] at H
    exact (H.derivWithin hu).symm.trans ((hd u).derivWithin hu)
  exact he ▸ hL.hasDerivWithinAt

namespace Coefficients

variable {Y₀ Y₁ : X → Target}
include h

theorem terminal_normal (hx : x ∈ D) :
    (n (T,x))⁻¹ • (terminal n T Y₀ Y₁ x).2 (1,0) = Y₁ x := by
  rw [terminal_time,inv_smul_smul₀ (h.positive _ ⟨right_mem_Icc.mpr h.time.le,hx⟩).ne']

theorem terminal_velocity (hx : x ∈ D) (he : A (Y₁ x) = Y₁ x) :
    velocity n A (T,x) (terminal n T Y₀ Y₁ x) = n (T,x) • Y₁ x := by
  rw [velocity,h.terminal_normal hx,he]

theorem terminal_differential {Z : Domain → State}
    (hZ : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ D))
    (hinit : ∀ y ∈ D, Z (T,y) = terminal n T Y₀ Y₁ y)
    (hx : x ∈ D) (he : A (Y₁ x) = Y₁ x)
    (hd : HasDerivWithinAt (fun s => Z (s,x))
      (rhs n Γ A B (T,x) (Z (T,x))) (Icc 0 T) T) :
    fderivWithin ℝ (fun z => (Z z).1) (Icc 0 T ×ˢ D) (T,x) = (Z (T,x)).2 := by
  let Y := fun z => (Z z).1
  let L := fderivWithin ℝ Y (Icc 0 T ×ˢ D) (T,x)
  have ht := right_mem_Icc.mpr h.time.le
  have hL : HasFDerivWithinAt Y L (Icc 0 T ×ˢ D) (T,x) :=
    (hZ.fst.differentiableOn (by simp) _ ⟨ht,hx⟩).hasFDerivWithinAt
  have hu : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) (Icc 0 T) T :=
    ((hasDerivAt_id' T).prodMk (hasDerivAt_const T x)).hasDerivWithinAt
  have htime := hL.comp_hasDerivWithinAt (f := fun s : ℝ => (s,x)) T hu (fun _ hs => ⟨hs,hx⟩)
  have hvel := first_derivative hd
  rw [hinit x hx,h.terminal_velocity hx he] at hvel
  have htime' : L (1,0) = n (T,x) • Y₁ x :=
    (htime.derivWithin (uniqueDiffOn_Icc h.time _ ht)).symm.trans
      (hvel.derivWithin (uniqueDiffOn_Icc h.time _ ht))
  have hs := hL.comp_hasFDerivAt x (hasFDerivAt_prodMk_right T x)
    ((h.isOpen.eventually_mem hx).mono fun _ hy => ⟨ht,hy⟩)
  have heq : Y ∘ (fun y => (T,y)) =ᶠ[𝓝 x] Y₀ :=
    (h.isOpen.eventually_mem hx).mono fun _ hy => congrArg Prod.fst (hinit _ hy)
  have hs' : L.comp (ContinuousLinearMap.inr ℝ ℝ X) = fderiv ℝ Y₀ x :=
    hs.fderiv.symm.trans heq.fderiv_eq
  change L = _
  rw [hinit _ hx]
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨a,u⟩ := v
  have hw : (a,u) = a • ((1:ℝ),(0:X)) + (0,u) := by simp
  rw [terminal_apply,hw,map_add,map_smul,htime']
  exact congrArg (_ + ·) (DFunLike.congr_fun hs' u)

end Coefficients
end Curvature.Registration.Scalar
