import Curvature.Geometry.BallVolume

/-!
# Comparing short paths inside a fixed ball

For `st:fd208-1:core-balls`, the distance infimum can be tested on
a single C¹ path. Compare its initial segment up to a first exit from
the unit ball of a fixed metric. The comparison uses only the open
ball because a single endpoint has zero measure.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.volumeRadius
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {a b d : BilinearField I M} (ha : IsRiemannian I a) (hb : IsRiemannian I b)
    {c r : ℝ} {x : M}

private theorem distance_prefix {γ : ℝ → M} {t : ℝ} (hc : 0 < c)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : γ 0 = x) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1))
    (hl : hb.elength γ 0 1 < ENNReal.ofReal (c*r))
    (h : ∀ s ∈ Ico 0 t, ∀ v, c^2 * a (γ s) v v ≤ b (γ s) v v) :
    γ t ∈ ha.spatialBall x r := by
  have he : ENNReal.ofReal c * ha.elength γ 0 t ≤ hb.elength γ 0 t := by
    rw [ha.elength_eq,hb.elength_eq,← restrict_Ioo_eq_restrict_Icc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
    rw [← ENNReal.ofReal_mul hc.le,ha.speed_eq,hb.speed_eq]
    apply ENNReal.ofReal_le_ofReal
    have hh := Real.sqrt_le_sqrt (h s ⟨hs.1.le,hs.2⟩ (mfderiv 𝓘(ℝ) I γ s 1))
    rwa [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le] at hh
  have h₁ := ha.edist_le_elength ht.1 (hγ.mono (Icc_subset_Icc le_rfl ht.2))
  rw [hx] at h₁
  rw [ENNReal.ofReal_mul hc.le,← hb.elength_add γ ht.1 ht.2] at hl
  exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top).mp (((mul_le_mul_right h₁ _).trans he).trans_lt
      (lt_of_le_of_lt le_self_add hl))

variable [T2Space M]

theorem short_ball_subset (hd : IsRiemannian I d) (hc : 0 < c) (hr : r ≤ 1)
    (h₁ : ∀ y ∈ hd.spatialBall x 1, ∀ v, c^2 * d y v v ≤ b y v v)
    (h₂ : ∀ y ∈ hd.spatialBall x 1, ∀ v, c^2 * a y v v ≤ b y v v) :
    hb.spatialBall x (c*r) ⊆ ha.spatialBall x r := by
  intro y hy
  obtain ⟨γ,hx,hy',hγ,hl⟩ := hb.exists_smooth_lt hy
  have hm : MapsTo γ (Icc 0 1) (hd.spatialBall x 1) := by
    by_contra hn
    have h₀ : γ 0 ∈ hd.spatialBall x 1 := by
      letI : EMetricSpace M := hd.emetric
      rw [hx]
      change hd.edist x x < ENNReal.ofReal 1
      rw [show hd.edist x x = 0 from edist_self x,ENNReal.ofReal_one]
      exact zero_lt_one
    obtain ⟨t,ht,he,hp,_⟩ := Patch.first_exit hγ.continuousOn (hd.isOpen_spatialBall x 1)
      h₀ (by unfold MapsTo at hn; push Not at hn; exact hn)
    have hq : hd.edist x (γ t) < ENNReal.ofReal r :=
      distance_prefix hd hb hc ⟨ht.1.le,ht.2⟩ hx hγ hl (fun s hs => h₁ _ (hp hs))
    exact he (hq.trans_le (ENNReal.ofReal_le_ofReal hr))
  rw [← hy']
  exact distance_prefix ha hb hc (right_mem_Icc.mpr zero_le_one) hx hγ hl
    (fun s hs => h₂ _ (hm (Ico_subset_Icc_self hs)))

end Curvature.volumeRadius
