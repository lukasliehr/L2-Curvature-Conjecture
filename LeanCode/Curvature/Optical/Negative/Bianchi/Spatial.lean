import Curvature.Optical.Negative.Bianchi.Slots

/-!
# The summed spatial correction

For `st:mainresultpres:retained-null:bianchi` both κ terms on the
null pair have the same underlying curvature entry. Their coefficients
are opposite. The remaining two contractions each occur twice.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bianchi.Frame
open NormalFoliation
open Tensor (oneFormEquiv)
open Bel.Null (Index J)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {o : f.Oriented} {p : I × M} (F : Frame f o p)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem chi_symm (i j : Index) : F.matrix f.chi i j = F.matrix f.chi j i := by
  letI := tangent_finite 𝓘(ℝ,ℝ × E) p
  have h := f.phase.chi_symm F.hp (F.basis F.mem i) (F.basis F.mem j)
  simp only [F.basis_val] at h
  exact h

theorem chiBar_symm (i j : Index) : F.matrix f.chiBar i j = F.matrix f.chiBar j i := by
  letI := tangent_finite 𝓘(ℝ,ℝ × E) p
  have h := f.chiBar_symm F.hp (F.basis F.mem i) (F.basis F.mem j)
  simp only [F.basis_val] at h
  exact h

private theorem contract (c i : Index) (H : Index → ℝ) (u : Index → ℝ) :
    (∑ j, H j * ((if i = j then 1 else 0) * u c - (if c = j then 1 else 0) * u i)) =
      H i * u c - H c * u i := by
  simp [mul_sub, ite_mul, mul_ite, Finset.sum_sub_distrib]

private theorem slots_c (c i : Index) :
    slots a.smooth (F.e c) (F.e c) (F.e i) f.B f.L p =
      2 * (F.matrix f.chiBar i c * F.comp f.beta c - F.matrix f.chiBar c c * F.comp f.beta i) +
      2 * (F.matrix f.chi i c * F.comp f.betaBar c - F.matrix f.chi c c * F.comp f.betaBar i) := by
  have h₁ (j : Index) : pair a (F.e c p) (F.e i p) (F.e j p) (f.L p) =
      (if i = j then 1 else 0) * F.comp f.beta c - (if c = j then 1 else 0) * F.comp f.beta i := by
    rw [pair_apply, a.smooth.pair_symmetry]
    exact (F.spatial_slots c i j).1
  have h₂ (j : Index) : pair a (F.e c p) (F.e i p) (f.B p) (F.e j p) =
      (if i = j then 1 else 0) * F.comp f.betaBar c - (if c = j then 1 else 0) * F.comp f.betaBar i := by
    rw [pair_apply, a.smooth.pair_symmetry]
    exact (F.spatial_slots c i j).2
  rw [slots_pairs,F.e_e,F.e_e,F.e_B,F.e_L]
  simp only [map_add, map_sub, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul, h₁, h₂]
  rw [contract,contract]
  simp only [pair_apply, F.L_e_B_L, F.B_e_B_L, F.beta, F.betaBar F.mem]
  rw [F.chiBar_symm c i, F.chi_symm c i]
  unfold comp
  ring

theorem slots_C (i : Index) :
    (∑ c, slots a.smooth (F.e c) (F.e c) (F.e i) f.B f.L p) =
      2 * (F.comp (f.screen.dot f.chiBar f.beta) i - f.tauBar p * F.comp f.beta i) +
      2 * (F.comp (f.screen.dot f.chi f.betaBar) i - f.tau p * F.comp f.betaBar i) := by
  have h₁ : f.tau p = ∑ c, F.matrix f.chi c c := F.trace _
  have h₂ : f.tauBar p = ∑ c, F.matrix f.chiBar c c := F.trace _
  simp only [F.slots_c, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul, F.dot, h₁, h₂]

theorem dot_hat (i : Index) :
    F.comp (f.screen.dot f.chiBarHat f.beta) i =
      F.comp (f.screen.dot f.chiBar f.beta) i - f.tauBar p / 2 * F.comp f.beta i := by
  letI := tangent_finite 𝓘(ℝ,ℝ × E) p
  have h (j : Index) : F.matrix f.chiBarHat i j =
      F.matrix f.chiBar i j - f.tauBar p / 2 * if i = j then 1 else 0 := by
    have H := f.screen.traceFree_apply f.dimension_four f.chiBar (F.basis F.mem i) (F.basis F.mem j)
    rw [F.ortho F.mem i j, F.basis_val, F.basis_val] at H
    exact H
  rw [F.dot,F.dot]
  simp only [h, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem slot_combination (i : Index) :
    -(1/2 : ℝ) * slots a.smooth f.L f.B (F.e i) f.B f.L p +
      (1/2 : ℝ) * (∑ c, slots a.smooth (F.e c) (F.e c) (F.e i) f.B f.L p) -
      (1/4 : ℝ) * slots a.smooth (F.e i) f.L f.B f.B f.L p =
      F.comp (f.bianchiError o) i := by
  have he : F.comp (f.bianchiError o) i =
      (f.d p - f.tau p) * F.comp f.betaBar i +
      2 * F.comp (f.screen.dot f.chiBarHat f.beta) i -
      3 * f.rho p * F.comp f.zetaBar i +
      3 * f.sigmaField o p * F.comp (f.star o f.zetaBar) i := by
    simp only [comp, Negative.bianchiError, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.smul_apply', map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [F.slots_L,F.slots_C,F.slots_A,he,F.dot_hat]
  ring

end Curvature.Optical.Bianchi.Frame
