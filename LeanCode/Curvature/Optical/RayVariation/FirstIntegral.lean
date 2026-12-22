import Curvature.Optical.RayVariation.Bounds

/-!
# First integral before projection inversion

Lemma `st:fd031-1:ray-first-integral`. The Hamiltonian is positively homogeneous of degree one
in the momentum. The resulting identities make the pairing of the momentum with every label
derivative of the position constant in time. The label space is arbitrary, so the same
integral applies later to angular derivatives.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

open Angular (Sphere Space)
open Parabolic (spatialDeriv)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

/-- A function with vanishing one-sided derivative on an interval is constant. -/
theorem constant_on {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {I : Set ℝ}
    (hI : I.OrdConnected) {f : ℝ → V} (h : ∀ t ∈ I, HasDerivWithinAt f 0 I t) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) : f t = f s := by
  have hn := (convex_iff_ordConnected.mpr hI).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) h (fun _ _ => norm_zero.le) hs ht
  rw [zero_mul] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

namespace NormalData

variable {B : NormalBounds} (D : NormalData B) (σ : Sign) {t : ℝ}

section Homogeneous

variable (ht : t ∈ Icc 0 B.L) (x : Space) {p : Space} (hp : p ≠ 0)
include ht hp

/-- The identity `pᵀH_p = H`. -/
theorem momentum_Hp : ⟪p,D.Hp σ t x p⟫ = D.H σ t x p :=
  (real_inner_comm _ _).trans (D.euler σ ht x hp)

theorem rho_sq : D.rho t x p ^ 2 = bilinear (D.Q (t,x)) p p :=
  Real.sq_sqrt (D.Q_pos ht x hp).le

/-- The identity `pᵀH_px = H_xᵀ`. -/
theorem momentum_Hpx (u : Space) : ⟪p,D.Hpx σ t x p u⟫ = ⟪D.Hx σ t x p,u⟫ := by
  have hr := (D.rho_pos ht x hp).ne'
  rw [real_inner_comm,D.Hpx_inner σ ht x hp,D.Hx_inner σ ht x hp,← D.rho_sq ht x hp]
  field_simp
  ring

/-- The identity `pᵀH_pp = 0`. -/
theorem momentum_Hpp (u : Space) : ⟪p,D.Hpp σ t x p u⟫ = 0 := by
  have hr := (D.rho_pos ht x hp).ne'
  rw [real_inner_comm,D.Hpp_inner σ ht x hp,← D.rho_sq ht x hp,
    bilinear_symm (D.Q_symmetric ht x) p u]
  field_simp
  ring

end Homogeneous

/-- The momentum pairs with each label derivative of the position to a constant in time. -/
theorem label_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Q : ℝ × E → Space} {z : E} (hX : ∀ s ∈ Icc 0 B.L, Slab.Germ (Icc 0 B.L) X (s,z))
    (hQ : ∀ s ∈ Icc 0 B.L, Slab.Germ (Icc 0 B.L) Q (s,z)) (hn : ∀ s ∈ Icc 0 B.L, Q (s,z) ≠ 0)
    (h₁ : ∀ s ∈ Icc 0 B.L, ∀ᶠ y in 𝓝 z, HasDerivWithinAt (fun r => X (r,y))
      (-D.Hp σ s (X (s,y)) (Q (s,y))) (Icc 0 B.L) s)
    (h₂ : ∀ s ∈ Icc 0 B.L, ∀ᶠ y in 𝓝 z, HasDerivWithinAt (fun r => Q (r,y))
      (D.Hx σ s (X (s,y)) (Q (s,y))) (Icc 0 B.L) s) (ht : t ∈ Icc 0 B.L) (v : E) :
    ⟪Q (t,z),spatialDeriv X (t,z) v⟫ = ⟪Q (0,z),spatialDeriv X (0,z) v⟫ := by
  refine constant_on (I := Icc 0 B.L) ordConnected_Icc
    (f := fun s => ⟪Q (s,z),spatialDeriv X (s,z) v⟫) (fun s hs => ?_)
    (left_mem_Icc.mpr B.time_pos.le) ht
  have hJ := (D.label_variation σ hs (hX s hs) (hQ s hs) (hn s hs) (h₁ s hs) (h₂ s hs)).1
  have hv : HasDerivWithinAt (fun r => spatialDeriv X (r,z) v)
      (-D.Hpx σ s (X (s,z)) (Q (s,z)) (spatialDeriv X (s,z) v) -
        D.Hpp σ s (X (s,z)) (Q (s,z)) (spatialDeriv Q (s,z) v)) (Icc 0 B.L) s :=
    (ContinuousLinearMap.apply ℝ Space v).hasFDerivAt.comp_hasDerivWithinAt s hJ
  refine ((h₂ s hs).self_of_nhds.inner ℝ hv).congr_deriv ?_
  rw [inner_sub_right,inner_neg_right,D.momentum_Hpx σ hs _ (hn s hs),
    D.momentum_Hpp σ hs _ (hn s hs)]
  ring

/-- Lemma `st:fd031-1:ray-first-integral`, `P_tᵀD_yF_t = D_xa_σ(y,ω)`. -/
theorem Rays.first_integral {D : NormalData B} {σ : Sign} (R : D.Rays σ) (ht : t ∈ Icc 0 B.L)
    (y : Space) (w : Sphere) (v : Space) :
    ⟪R.P (t,y,w),R.J t y w v⟫ = Dx (signed D.a σ) w y v := by
  have h := D.label_integral σ (X := fun z : Event => R.F (z.1,z.2,w))
    (Q := fun z : Event => R.P (z.1,z.2,w)) (z := y)
    (fun s hs => fixed_angle R.smoothF w _ ⟨hs,mem_univ _⟩)
    (fun s hs => fixed_angle R.smoothP w _ ⟨hs,mem_univ _⟩) (fun s hs => R.nonzero s hs y w)
    (fun s hs => .of_forall fun x => R.position s hs x w)
    (fun s hs => .of_forall fun x => R.momentum s hs x w) ht v
  refine h.trans ?_
  change ⟪R.P (0,y,w),R.J 0 y w v⟫ = _
  rw [R.J_zero,R.initialP]
  exact column_apply _ _

end NormalData
end Curvature.Optical
