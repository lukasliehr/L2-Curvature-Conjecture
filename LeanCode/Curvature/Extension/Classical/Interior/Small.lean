import Curvature.Extension.Classical.Interior.Nonlinear
import Curvature.Extension.Classical.Interior.CorrectionBounds

/-!
# One threshold for all scales and orders

The threshold only uses the initial extension, the radius of the
constraint map and its first derivative bound. All estimates at
positive orders use this same threshold.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

open Residual
attribute [local instance] correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

structure Threshold (ε B : ℝ) : Prop where
  positive : 0 < ε
  le_one : ε ≤ 1
  bound : 1 ≤ B
  extension : ∀ {χ : Radial.Transition} {R E : ℝ} {u : X → SourceValue} {v : X → CorrectionValue},
    System χ R E u v → Extends (closure (shellD : Set X)) v (B * E)
  small : ∀ {z : Correction}, ‖z‖ ≤ B * ε →
    ‖z‖ < τ ∧ ‖fderiv ℝ N z‖ ≤ 1 ∧ ‖fderiv ℝ N z‖ * nearConstant ≤ 1/2

theorem exists_threshold : ∃ ε B, Threshold ε B := by
  obtain ⟨B,hB,hb⟩ := initial_extension
  obtain ⟨D,hD,hd⟩ := N_deriv_bound
  have hb' : 0 < B := zero_lt_one.trans_le hB
  have ht := τ_pos
  have hn := near_ge_one
  have hn' := zero_lt_one.trans_le hn
  let ε := min 1 (min (τ/2/B) ((1/2)/(D*B*nearConstant)))
  refine ⟨ε,B,by unfold ε; positivity,min_le_left _ _,hB,hb,?_⟩
  intro z hz
  have hε : ε ≤ τ/2/B := le_trans (min_le_right _ _) (min_le_left _ _)
  have he : ε ≤ (1/2)/(D*B*nearConstant) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hz' : ‖z‖ < τ := hz.trans_lt (lt_of_le_of_lt (by
    rw [mul_comm]; exact (le_div_iff₀ hb').mp hε) (half_lt_self ht))
  have h := hd z (mem_ball_zero_iff.mpr hz')
  have hp : ‖fderiv ℝ N z‖ * nearConstant ≤ 1/2 := calc
    _ ≤ D * (B*ε) * nearConstant :=
      mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hz hD.le)) hn'.le
    _ = ε * (D*B*nearConstant) := by ring
    _ ≤ _ := (le_div_iff₀ (by positivity)).mp he
  exact ⟨hz',by nlinarith [norm_nonneg (fderiv ℝ N z)],hp⟩

variable {χ : Radial.Transition} {R E ε B : ℝ} {u : X → SourceValue} {v : X → CorrectionValue}

theorem Threshold.elliptic (hε : Threshold ε B) (h : System χ R E u v) (he : E ≤ ε) :
    ∀ x ∈ closure (shellD : Set X), ∀ w : X,
      (1/2:ℝ) * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (metricValue v x).mulVec w.ofLp := by
  obtain ⟨z,hz,g,hg,_,hr,hg'⟩ := hε.extension h
  have hz' := (hε.small (hz.trans (mul_le_mul_of_nonneg_left he
    (zero_le_one.trans hε.bound)))).1
  intro x hx w
  have hh : g x = v x := (hg'.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
  have heq : metricValue g x = metricValue v x := by simp [metricValue,matrixField,first,hh]
  rw [← heq]
  exact local_metric hz' hg hr x w

theorem lower_scale {p : ℕ} {a b d C D U : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hU : 0 ≤ U)
    (hb : 0 < b) (hb' : b ≤ 1) (ha : a ≤ 1) (hd : a*d ≤ 1/2) :
    a * (d * U + C * (b^p)⁻¹ * E) + D * E ≤
      (1/2) * U + (C+D) * (b^p)⁻¹ * E := by
  have hv : 1 ≤ (b^p)⁻¹ := one_le_inv₀ (by positivity) |>.mpr
    (pow_le_one₀ hb.le hb')
  rw [mul_add a, ← mul_assoc a d, add_assoc, add_mul C D, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hd hU)
    (add_le_add (mul_le_of_le_one_left (by positivity) ha)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD hv) hE))

theorem Threshold.step {m : ℕ} (hm : 0 < m) (hε : Threshold ε B)
    (h : System χ R E u v) (he : E ≤ ε) {S : Set X}
    (hk : IsCompact S) (hs : S ⊆ closure (shellD : Set X))
    {A C U b : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hb : 0 < b) (hb' : b ≤ 1)
    (hlow : ∀ n, n < m → Controls S n v (A * E))
    {σ : Fin m → X} (hσ : UnitDirections σ)
    (htop : Extends S (jet σ v) (nearConstant * U + C * (b^(m+3))⁻¹ * E))
    {M : ℕ → ℝ} (hM : ∀ j, 1 ≤ M j)
    (hbound : ∀ j, ∀ z ∈ ball (0:Correction) τ, ‖iteratedFDeriv ℝ j N z‖ ≤ M j) :
    lpNorm (jet σ u) 2 (volume.restrict S) ≤ 1/2*U +
      (C + remainderConstant m M A) * (b^(m+3))⁻¹ * E := by
  obtain ⟨z,hz,w,hw,hc,hr,hwv⟩ := hε.extension h
  obtain ⟨hz',hd,hd'⟩ := hε.small (hz.trans (mul_le_mul_of_nonneg_left he
    (zero_le_one.trans hε.bound)))
  have heq := hwv.filter_mono (nhdsSet_mono hs)
  have hsource : u =ᶠ[𝓝ˢ S] nonlinear w := by
    refine EventuallyEq.trans ?_ (nonlinear_local heq).symm
    refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    exact mem_of_superset (shellG.isOpen.mem_nhds (closure_shellD_subset (hs hx)))
      fun _ hy => h.equation hy
  have hlow' (n) (hn : n < m) : Controls S n w (A*E) :=
    fun ξ hξ => (hlow n hn ξ hξ).congr (jet_congr heq ξ).symm
  have hs' := source_local_estimate hk hs hz' hw hc hr h.source hsource
    ⟨h.nonneg,he.trans hε.le_one⟩ hA hlow' hm hσ (htop.congr (jet_congr heq σ).symm)
    hM (fun j => hbound j z (mem_ball_zero_iff.mpr hz'))
  exact hs'.trans (lower_scale hC (remainder_nonneg m hM hA) h.nonneg hU hb hb' hd hd')

end Curvature.Extension.Classical.Interior
