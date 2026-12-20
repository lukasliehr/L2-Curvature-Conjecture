import Curvature.Measure.BallsDensity.Contraction
import Curvature.Measure.Mollifier.Local

/-!
# A single approximation for every weak derivative

The field is extended by zero before mollification. We evaluate the
mollification at points contracted towards the center. For a point in
the open ball the full closed kernel ball then lies strictly inside the
original domain. This avoids any assumption about traces on its boundary.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions

noncomputable section

namespace Curvature.Sobolev.BallApprox

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞}
    {f g : V → E} {c : V} {R t : ℝ}

theorem directional_shrink (hf : ContDiff ℝ ∞ f) (vs : List V) (c : V) (t : ℝ) :
    directional vs (f ∘ shrink c t) = pull c t vs.length (directional vs f) := by
  induction vs with
  | nil => simp [directional, pull]
  | cons v vs ih =>
    rw [directional, ih]
    funext y
    have hs : HasFDerivAt (shrink c t) (t • ContinuousLinearMap.id ℝ V) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul t).const_add ((1-t) • c)
    have h := (((directional_contDiff hf vs).differentiable (by simp)
      (shrink c t y)).hasFDerivAt.comp y hs).const_smul (t ^ vs.length)
    dsimp only [pull, Pi.smul_apply, Function.comp_apply]
    rw [h.fderiv]
    simp [directional, pow_succ, mul_smul]

theorem closedBall_shrink (ht : 0 < t) {x : V} (hx : x ∈ ball c R) :
    closedBall (shrink c t x) ((1-t) * R) ⊆ ball c R := by
  intro y hy
  rw [mem_ball]
  have hs : dist (shrink c t x) c = t * dist x c := by
    rw [dist_eq_norm, shrink_sub_center, norm_smul, Real.norm_of_nonneg ht.le, dist_eq_norm]
  have h := add_lt_add_of_le_of_lt (mem_closedBall.mp hy)
    (mul_lt_mul_of_pos_left (mem_ball.mp hx) ht)
  exact (dist_triangle y (shrink c t x) c).trans_lt (by rw [hs]; linarith)

def domain (c : V) (R : ℝ) : Opens V := ⟨ball c R, isOpen_ball⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace E]
    {vs : List V} (ρ : Mollifier V)

theorem directional_approximation (hρ : ρ.radius = 1) (ht : 0 < t) (hr : 0 < (1-t) * R)
    (hf : LocallyIntegrable ((ball c R).indicator f))
    (hw : HasWeakDeriv volume (domain c R) vs f g) :
    EqOn (directional vs ((ρ.convolve hr ((ball c R).indicator f)) ∘ shrink c t))
      (pull c t vs.length (ρ.convolve hr ((ball c R).indicator g))) (ball c R) := by
  have hw' : HasWeakDeriv volume (domain c R) vs ((ball c R).indicator f)
      ((ball c R).indicator g) :=
    hw.congr (indicator_ae_eq_restrict measurableSet_ball).symm
      (indicator_ae_eq_restrict measurableSet_ball).symm
  rw [directional_shrink (ρ.contDiff_convolve hr hf)]
  intro x hx
  have hs : closedBall (shrink c t x) ((1-t) * R * ρ.radius) ⊆ domain c R := by
    rw [hρ, mul_one]
    exact closedBall_shrink ht hx
  exact congrArg (fun z ↦ t ^ vs.length • z) (ρ.weak_derivative hr hs hw')

theorem tendsto_directional (hρ : ρ.radius = 1) (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp f p (volume.restrict (ball c R))) (hg : MemLp g p (volume.restrict (ball c R)))
    (hw : HasWeakDeriv volume (domain c R) vs f g)
    {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) (ht : Tendsto u atTop (𝓝 1))
    (hr : ∀ n, 0 < (1-u n) * R) :
    Tendsto (fun n ↦ eLpNorm (directional vs
      ((ρ.convolve (hr n) ((ball c R).indicator f)) ∘ shrink c (u n)) - g) p
        (volume.restrict (ball c R))) atTop (𝓝 0) := by
  have hfi := ((memLp_indicator_iff_restrict measurableSet_ball).mpr hf).locallyIntegrable hp
  have hgi := (memLp_indicator_iff_restrict measurableSet_ball).mpr hg
  have hlim : Tendsto (fun n ↦ (1-u n) * R) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const R
  have h := tendsto_pull hp hpt hgi c R vs.length hu ht
    (fun n ↦ (ρ.contDiff_convolve (hr n) (hgi.locallyIntegrable hp)).continuous)
    (ρ.tendsto_convolve hp hpt hgi hr hlim)
  refine h.congr fun n ↦ eLpNorm_congr_ae ?_
  have hd := directional_approximation ρ hρ (hu n) (hr n) hfi hw
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  dsimp only [Pi.sub_apply]
  rw [hd hx, indicator_of_mem hx]

end Curvature.Sobolev.BallApprox
