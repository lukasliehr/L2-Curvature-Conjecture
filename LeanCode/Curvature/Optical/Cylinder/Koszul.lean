import Curvature.Optical.Cylinder.Full
import Curvature.Optical.Cylinder.Regular

/-!
# Koszul formula for the null metric

For `st:first-optical:cylinder` the coordinate fields commute. Their
pairings are determined by the section block, since the generator is
null and orthogonal to the screen. This also gives the evolution of
the section metric and the null acceleration.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base}

local notation "D" => domain s

set_option backward.isDefEq.respectTransparency false

theorem n_pos (z : Base) : 0 < A.n z := lapse_pos (A.timelike _)

include A in
theorem unique (hz : z ∈ D) : UniqueDiffWithinAt ℝ D z := ClosedData.unique A.time.1 _ hz

theorem n_diff (hz : z ∈ D) : DifferentiableWithinAt ℝ A.n D z :=
  (A.n_smooth z hz).differentiableWithinAt (by simp)

theorem γ_diff (hz : z ∈ D) : DifferentiableWithinAt ℝ A.γ D z :=
  (A.γ_smooth z hz).differentiableWithinAt (by simp)

/-- The pulled back null metric only has its section block. -/
theorem pushed_metric (hz : z ∈ D) (V W : Base) :
    g (A.Φ z) (A.push z V) (A.push z W) = A.γ z V.2 W.2 := by
  have h₁ : g (A.Φ z) (A.T (A.Φ z)) (A.identify z W) = 0 := A.identify_spatial hz W
  have h₂ : g (A.Φ z) (A.identify z V) (A.T (A.Φ z)) = 0 :=
    (A.metric.symm _ _ _).trans (A.identify_spatial hz V)
  rw [A.push_eq hz V,A.push_eq hz W]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,h₁,h₂,A.T_unit,
    A.identify_isometry hz,A.h_apply]
  ring

theorem L_lift (hz : z ∈ D) (x : X) : g (A.Φ z) (L I g t u (A.Φ z)) (A.lift z x) = 0 := by
  rw [L,map_add,add_apply,A.N_lift hz]
  exact (add_zero _).trans (A.T_lift hz x)

theorem dγ_apply (hz : z ∈ D) (V : Base) (v w : X) :
    fderivWithin ℝ (fun y => A.γ y v w) D z V = fderivWithin ℝ A.γ D z V v w := by
  have h := A.γ_diff hz
  rw [fderivWithin_clm_apply (A.unique hz) (h.clm_apply (differentiableWithinAt_const _))
    (differentiableWithinAt_const _),fderivWithin_clm_apply (A.unique hz) h
    (differentiableWithinAt_const _)]
  simp

theorem pushed_pairing (hz : z ∈ D) (V Y W : Base) :
    fderivWithin ℝ A.γ D z V Y.2 W.2 =
      g (A.Φ z) (A.full (A.pushed Y) z V) (A.push z W) +
        g (A.Φ z) (A.push z Y) (A.full (A.pushed W) z V) := by
  rw [← A.dγ_apply hz,← fderivWithin_congr (fun y hy => A.pushed_metric hy Y W)
    (A.pushed_metric hz Y W)]
  exact A.pairing hz (A.pushed_diff hz Y) (A.pushed_diff hz W) V

theorem koszul (hz : z ∈ D) (V Y W : Base) :
    2 * g (A.Φ z) (A.full (A.pushed Y) z V) (A.push z W) =
      fderivWithin ℝ A.γ D z V Y.2 W.2 + fderivWithin ℝ A.γ D z Y V.2 W.2 -
        fderivWithin ℝ A.γ D z W V.2 Y.2 := by
  have h₁ := A.pushed_pairing hz V Y W
  have h₂ := A.pushed_pairing hz Y V W
  have h₃ := A.pushed_pairing hz W V Y
  rw [A.torsion hz Y V] at h₂
  rw [A.torsion hz W V,A.torsion hz W Y] at h₃
  rw [h₁,h₂,h₃,A.metric.symm (A.Φ z) (A.push z Y)]
  ring

theorem time_field (hz : z ∈ D) (V : Base) :
    A.full (A.pushed (1,0)) z V = fderivWithin ℝ A.n D z V • L I g t u (A.Φ z) +
      A.n z • A.metric.vectorDerivative (L I g t u) (A.Φ z) (A.push z V) := by
  have he : ∀ᶠ y in 𝓝[D] z, A.pushed (1,0) y = A.n y • A.restrict (L I g t u) y := by
    filter_upwards [self_mem_nhdsWithin] with y hy using A.velocity y hy
  rw [A.full_congr hz he,A.full_smul hz (A.restrict_diff A.L_smooth hz) (A.n_diff hz),
    A.full_restrict A.L_smooth hz]
  rfl

/-- The first variation of the section metric. -/
theorem γ_time (hz : z ∈ D) (v w : X) :
    fderivWithin ℝ A.γ D z (1,0) v w = 2 * A.n z * A.χ z v w := by
  have h := A.koszul hz (0,v) (1,0) (0,w)
  have hl : g (A.Φ z) (L I g t u (A.Φ z)) (A.push z (0,w)) = 0 := A.L_lift hz w
  rw [A.time_field hz,map_add,add_apply,map_smul,smul_apply,hl,smul_zero,zero_add,map_smul,
    smul_apply] at h
  simp only [map_zero,zero_apply,zero_add,sub_zero] at h
  rw [← h,mul_assoc]
  rfl

theorem χ_symm (hz : z ∈ D) (v w : X) : A.χ z v w = A.χ z w v := by
  have hs : fderivWithin ℝ A.γ D z (1,0) v w = fderivWithin ℝ A.γ D z (1,0) w v := by
    rw [← A.dγ_apply hz,← A.dγ_apply hz]
    exact congrArg (fun f => fderivWithin ℝ f D z (1,0)) (funext fun y => A.γ_symm y v w)
  rw [A.γ_time hz,A.γ_time hz] at hs
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (A.n_pos z).ne') hs

theorem L_acceleration (hz : z ∈ D) (w : X) :
    g (A.Φ z) (A.metric.vectorDerivative (L I g t u) (A.Φ z) (L I g t u (A.Φ z)))
      (A.lift z w) = 0 := by
  have h := A.koszul hz (1,0) (1,0) (0,w)
  have hl : g (A.Φ z) (L I g t u (A.Φ z)) (A.push z (0,w)) = 0 := A.L_lift hz w
  have hv : A.push z (1,0) = A.n z • L I g t u (A.Φ z) := A.velocity z hz
  rw [A.time_field hz,hv,map_add,add_apply,map_smul,smul_apply,hl,smul_zero,zero_add,map_smul,
    map_smul,map_smul,smul_apply,smul_apply] at h
  simp only [map_zero,zero_apply,add_zero,sub_zero,smul_eq_mul,mul_eq_zero,(A.n_pos z).ne',
    false_or,OfNat.ofNat_ne_zero] at h
  exact h

end Curvature.Optical.Cylinder.Data
