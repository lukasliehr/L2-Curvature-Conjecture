import Curvature.Extension.Classical.Interior.Shells.Basic
import Curvature.Measure.Mollifier

/-!
# Smooth regularization of shell indicators

The kernel is fixed at unit scale. Scaling the input and then scaling
back the mollification gives a derivative bound at each order with
one inverse length factor per slot. The constants depend only on the
chosen kernel, before any choice of shell radii or fields.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior.Shell

open Sobolev

private def kernel : Mollifier X := (exists_unit_mollifier (V := X)).choose

private theorem kernel_radius : kernel.radius = 1 :=
  (exists_unit_mollifier (V := X)).choose_spec.1

private def jetMass (m : ℕ) :=
  ∫ y, ‖iteratedFDeriv ℝ m (kernel.dilate one_pos).density y‖

private theorem jetMass_nonneg (m : ℕ) : 0 ≤ jetMass m := integral_nonneg fun _ ↦ norm_nonneg _

private theorem jet_bound {f : X → ℝ} (hf : LocallyIntegrable f) (hr : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (m : ℕ) (x : X) : ‖iteratedFDeriv ℝ m (kernel.convolve one_pos f) x‖ ≤ jetMass m := by
  let k := (kernel.dilate one_pos).density
  have hs : ContDiff ℝ ∞ k := (kernel.dilate one_pos).smooth
  have hk : HasCompactSupport k := (kernel.dilate one_pos).compact
  have hle := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hi : Integrable (fun y ↦ ‖iteratedFDeriv ℝ m k (x-y)‖) :=
    (((hs.continuous_iteratedFDeriv hle).comp (Homeomorph.subLeft x).continuous).integrable_of_hasCompactSupport
      ((hk.iteratedFDeriv m).comp_homeomorph (Homeomorph.subLeft x))).norm
  refine ContinuousMultilinearMap.opNorm_le_bound (jetMass_nonneg m) fun v ↦ ?_
  have hd {g : X → ℝ} (hg : ContDiff ℝ ∞ g) (y : X) :
      directional (List.ofFn v) g y = iteratedFDeriv ℝ m g y v :=
    directional_eq_iteratedFDeriv isOpen_univ (hg.of_le hle).contDiffOn le_rfl v (mem_univ y)
  rw [← hd (kernel.contDiff_convolve one_pos hf), kernel.directional_convolve one_pos hf]
  have hdom (y : X) :
      ‖directional (List.ofFn v) k (x-y) • f y‖ ≤
        ‖iteratedFDeriv ℝ m k (x-y)‖ * ∏ i, ‖v i‖ := by
    rw [hd hs, norm_smul, Real.norm_of_nonneg (hr y).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr y).2).trans
      ((iteratedFDeriv ℝ m k (x-y)).le_opNorm v)
  have he : jetMass m = ∫ y, ‖iteratedFDeriv ℝ m k (x-y)‖ :=
    (integral_sub_left_eq_self (fun z ↦ ‖iteratedFDeriv ℝ m k z‖) volume x).symm
  rw [he, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hi.mul_const _) (.of_forall hdom)

variable (H : Shell) (q b : ℝ)

private def step := ((fun z : X ↦ b • z) ⁻¹' H.stage q).indicator (fun _ ↦ (1:ℝ))

private theorem step_integrable : LocallyIntegrable (H.step q b) := by
  have hs : MeasurableSet (H.stage q) := isClosed_Icc.measurableSet.preimage continuous_norm.measurable
  have hm := hs.preimage (show Measurable (fun z : X ↦ b • z) by fun_prop)
  exact (locallyIntegrable_const (1:ℝ)).indicator hm

private theorem step_range (x : X) : H.step q b x ∈ Icc (0:ℝ) 1 := by
  unfold step
  by_cases hx : b • x ∈ H.stage q <;> simp [hx]

/-- This formula is smooth even for the unused zero or negative widths. -/
def cutoffAt (x : X) : ℝ := kernel.convolve one_pos (H.step q b) (b⁻¹ • x)

theorem cutoffAt_smooth : ContDiff ℝ ∞ (H.cutoffAt q b) :=
  (kernel.contDiff_convolve one_pos (H.step_integrable q b)).comp (contDiff_id.const_smul b⁻¹)

theorem cutoffAt_range (x : X) : H.cutoffAt q b x ∈ Icc (0:ℝ) 1 := by
  let w := b⁻¹ • x
  have hi := kernel.integrable_convolution one_pos (H.step_integrable q b) w
  have h₁ := kernel.integrable_convolution one_pos (locallyIntegrable_const (1:ℝ)) w
  refine ⟨integral_nonneg (fun y ↦ mul_nonneg ((kernel.dilate one_pos).nonneg _)
    (H.step_range q b y).1), ?_⟩
  refine le_trans (integral_mono hi h₁ ?_) (kernel.convolve_const one_pos 1 w).le
  exact fun y ↦ mul_le_mul_of_nonneg_left (H.step_range q b y).2
    ((kernel.dilate one_pos).nonneg _)

theorem cutoffAt_bound (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ q b : ℝ, 0 < b →
    ∀ x, ‖iteratedFDeriv ℝ m (H.cutoffAt q b) x‖ ≤ C * (b ^ m)⁻¹ := by
  refine ⟨jetMass m + 1, by linarith [jetMass_nonneg m], ?_⟩
  intro q b hb x
  let L : X →L[ℝ] X := b⁻¹ • ContinuousLinearMap.id ℝ X
  have hL : ‖L‖ ≤ b⁻¹ := by
    rw [show L = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  change ‖iteratedFDeriv ℝ m ((kernel.convolve one_pos (H.step q b)) ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (kernel.contDiff_convolve one_pos (H.step_integrable q b))
    x (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]
  exact mul_le_mul ((jet_bound (H.step_integrable q b) (H.step_range q b) m _).trans
    (le_add_of_nonneg_right zero_le_one))
    (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (by linarith [jetMass_nonneg m])

theorem cutoffAt_const {b : ℝ} (hb : 0 < b) {x : X} {r : ℝ}
    (h : ∀ y ∈ closedBall x b, (H.stage q).indicator (fun _ ↦ (1:ℝ)) y = r) :
    H.cutoffAt q b x = r := by
  refine (kernel.convolve_congr one_pos (f := H.step q b) (g := fun _ ↦ r)
    (x := b⁻¹ • x) ?_).trans (kernel.convolve_const one_pos r _)
  intro z hz
  have hy : b • z ∈ closedBall x b := by
    rw [mem_closedBall, dist_eq_norm,
      show b • z - x = b • (z - b⁻¹ • x) by rw [smul_sub, smul_inv_smul₀ hb.ne'],
      norm_smul, Real.norm_of_nonneg hb.le]
    rw [mem_closedBall, dist_eq_norm, kernel_radius, one_mul] at hz
    exact mul_le_of_le_one_right hb.le hz
  have he := h _ hy
  by_cases hs : b • z ∈ H.stage q <;> simpa [step, hs] using he

end Curvature.Extension.Classical.Interior.Shell
