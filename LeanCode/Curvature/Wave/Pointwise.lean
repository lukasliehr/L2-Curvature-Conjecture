import Curvature.Wave.System
import Mathlib.Tactic.Module

/-!
# Pointwise energy identity

Lemma 18.6 (`st:wave:pointwise`). All rules apply to the actual partial
derivatives of the coefficients. Local self-adjointness is differentiated
on the same time interval even at its two caps.
-/

open Filter Metric Set
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T : ℝ} {D : Set (Point d)} {p : Point d}
    {U F : Point d → Eucl q} {M : Point d → Operator q}

private def density (M : Point d → Operator q) (U : Point d → Eucl q) (p : Point d) : ℝ :=
  (1 / 2 : ℝ) * ⟪U p, M p (U p)⟫

private theorem density_rate (A A' : Operator q) (u u' : Eucl q) (h : IsSelfAdjoint A) :
    (1 / 2 : ℝ) * (⟪u, A' u + A u'⟫ + ⟪u', A u⟫) =
      ⟪u, A u'⟫ + (1 / 2 : ℝ) * ⟪u, A' u⟫ := by
  have he : ⟪u', A u⟫ = ⟪u, A u'⟫ := by
    rw [real_inner_comm]
    exact h.isSymmetric _ _
  rw [inner_add_right, he]
  ring

private theorem dt_density (ht : 0 < T) (ho : RelOpen T D) (hM : Regular T D M)
    (hU : Regular T D U) (hp : p ∈ D) (hs : IsSelfAdjoint (M p)) :
    dt T (density M U) p = ⟪U p, M p (dt T U p)⟫ + (1 / 2 : ℝ) * ⟪U p, dt T M p (U p)⟫ := by
  have h := ((hU.time p hp).inner ℝ ((hM.time p hp).clm_apply (hU.time p hp))).const_mul (1 / 2)
  exact (h.derivWithin (uniqueDiffOn_Icc ht _ (ho.time_mem hp))).trans
    (density_rate _ _ _ _ hs)

private theorem dx_density (hM : Regular T D M) (hU : Regular T D U)
    (hp : p ∈ D) (hs : IsSelfAdjoint (M p)) (j : Fin d) :
    dx (density M U) j p = ⟪U p, M p (dx U j p)⟫ + (1 / 2 : ℝ) * ⟪U p, dx M j p (U p)⟫ := by
  have h := ((hU.space j p hp).inner ℝ
    ((hM.space j p hp).clm_apply (hU.space j p hp))).const_mul (1 / 2)
  have he := h.deriv
  simp only [zero_smul, add_zero, Prod.mk.eta] at he
  exact he.trans (density_rate _ _ _ _ hs)

private theorem regular_density (ht : 0 < T) (ho : RelOpen T D) (hM : Regular T D M)
    (hU : Regular T D U) (hs : ∀ p ∈ D, IsSelfAdjoint (M p)) :
    Regular T D (density M U) where
  cont := continuousOn_const.mul (hU.cont.inner (𝕜 := ℝ) (hM.cont.clm_apply hU.cont))
  time p hp := by
    have h := ((hU.time p hp).inner ℝ
      ((hM.time p hp).clm_apply (hU.time p hp))).const_mul (1 / 2)
    exact h.differentiableWithinAt.hasDerivWithinAt
  space j p hp := by
    have h := ((hU.space j p hp).inner ℝ
      ((hM.space j p hp).clm_apply (hU.space j p hp))).const_mul (1 / 2)
    exact h.differentiableAt.hasDerivAt
  dt_cont := by
    have hc : ContinuousOn (fun p => ⟪U p, M p (dt T U p)⟫ +
        (1 / 2 : ℝ) * ⟪U p, dt T M p (U p)⟫) D :=
      (hU.cont.inner (hM.cont.clm_apply hU.dt_cont)).add
        (continuousOn_const.mul (hU.cont.inner (hM.dt_cont.clm_apply hU.cont)))
    exact hc.congr fun p hp => dt_density ht ho hM hU hp (hs p hp)
  dx_cont j := by
    have hc : ContinuousOn (fun p => ⟪U p, M p (dx U j p)⟫ +
        (1 / 2 : ℝ) * ⟪U p, dx M j p (U p)⟫) D :=
      (hU.cont.inner (hM.cont.clm_apply (hU.dx_cont j))).add
        (continuousOn_const.mul (hU.cont.inner ((hM.dx_cont j).clm_apply hU.cont)))
    exact hc.congr fun p hp => dx_density hM hU hp (hs p hp) j

namespace System.RegularOn

theorem energy_reg (hS : S.RegularOn T D) (hU : Regular T D U) :
    Regular T D (S.energy U) :=
  regular_density hS.t_pos hS.relative_open hS.A₀_reg hU hS.A₀_sym

theorem flux_reg (hS : S.RegularOn T D) (hU : Regular T D U) (j : Fin d) :
    Regular T D (S.flux U j) :=
  regular_density hS.t_pos hS.relative_open (hS.A_reg j) hU (hS.A_sym j)

theorem dt_energy (hS : S.RegularOn T D) (hU : Regular T D U) (hp : p ∈ D) :
    dt T (S.energy U) p = ⟪U p, S.A₀ p (dt T U p)⟫ +
      (1 / 2 : ℝ) * ⟪U p, dt T S.A₀ p (U p)⟫ :=
  dt_density hS.t_pos hS.relative_open hS.A₀_reg hU hp (hS.A₀_sym p hp)

theorem dx_flux (hS : S.RegularOn T D) (hU : Regular T D U) (hp : p ∈ D) (j : Fin d) :
    dx (S.flux U j) j p = ⟪U p, S.A j p (dx U j p)⟫ +
      (1 / 2 : ℝ) * ⟪U p, dx (S.A j) j p (U p)⟫ :=
  dx_density (hS.A_reg j) hU hp (hS.A_sym j p hp) j

theorem dt_A₀_sym (hS : S.RegularOn T D) (hp : p ∈ D) : IsSelfAdjoint (dt T S.A₀ p) := by
  have h : HasDerivWithinAt (fun s => S.A₀ (s, p.2)) (star (dt T S.A₀ p)) (Icc 0 T) p.1 := by
    refine (hS.A₀_reg.time p hp).star.congr_of_eventuallyEq ?_ (Eq.symm (hS.A₀_sym p hp))
    exact (hS.relative_open.eventually_time hp).mono fun _ hs => Eq.symm (hS.A₀_sym _ hs)
  exact (h.derivWithin (uniqueDiffOn_Icc hS.t_pos _ (hS.relative_open.time_mem hp))).symm

theorem dx_A_sym (hS : S.RegularOn T D) (hp : p ∈ D) (i j : Fin d) :
    IsSelfAdjoint (dx (S.A i) j p) := by
  have h : HasDerivAt (fun s : ℝ => S.A i (p.1, p.2 + s • EuclideanSpace.single j 1))
      (star (dx (S.A i) j p)) 0 := by
    apply ((hS.A_reg i).space j p hp).star.congr_of_eventuallyEq
    exact (hS.relative_open.eventually_space hp j).mono fun _ hs => Eq.symm (hS.A_sym i _ hs)
  exact h.deriv.symm

private theorem sym_average {E : Type*} [AddCommGroup E] [Module ℝ E] [StarAddMonoid E]
    [StarModule ℝ E] (a b : E) (f : Fin d → E) (ha : star a = a) (hf : ∀ j, star (f j) = f j) :
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (∑ j, f j) - b +
      star ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (∑ j, f j) - b)) =
      (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (∑ j, f j) - (1 / 2 : ℝ) • (b + star b) := by
  simp only [star_sub, star_add, star_smul, star_trivial, star_sum, ha, hf]
  module

theorem symCorrection_eq (hS : S.RegularOn T D) (hp : p ∈ D) :
    S.symCorrection T p = (1 / 2 : ℝ) • dt T S.A₀ p +
      (1 / 2 : ℝ) • (∑ j, dx (S.A j) j p) - (1 / 2 : ℝ) • (S.B p + star (S.B p)) := by
  exact sym_average (dt T S.A₀ p) (S.B p) (fun j => dx (S.A j) j p)
    (hS.dt_A₀_sym hp) (fun j => hS.dx_A_sym hp j j)

end System.RegularOn

theorem System.correction_quadratic (S : System d q) (T : ℝ) (p : Point d) (ξ : Eucl q) :
    ⟪ξ, S.correction T p ξ⟫ = ⟪ξ, S.symCorrection T p ξ⟫ := by
  simp only [System.symCorrection, smul_apply, add_apply,
    real_inner_smul_right, inner_add_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm (S.correction T p ξ)]
  ring

/-- **Lemma 18.6** (`st:wave:pointwise`). This pointwise identity needs
no additional continuity assumption on the source. -/
theorem pointwise (hS : S.RegularOn T D) (hU : Regular T D U) (hs : S.Solves T D U F)
    (hp : p ∈ D) : dt T (S.energy U) p + (∑ j, dx (S.flux U j) j p) =
      ⟪U p, F p⟫ + ⟪U p, S.correction T p (U p)⟫ := by
  rw [hS.dt_energy hU hp, ← hs p hp]
  simp only [hS.dx_flux hU hp, System.correction, add_apply,
    sub_apply, smul_apply, sum_apply,
    inner_add_right, inner_sub_right, inner_sum, real_inner_smul_right, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

end Curvature.Wave
