import Curvature.Extension.Ball.Operator
import Curvature.Extension.Ball.Glue
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Moment matching for the full Fréchet derivatives

Scale the last coordinate of a smooth compactly supported profile on
both sides of zero. Absolute moments control the series on the entire
space. Multilinear expansion in the spatial and temporal components
then identifies each mixed derivative at parameter zero.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : X × ℝ → E}

def stretch (r : ℝ) : (X × ℝ) →L[ℝ] (X × ℝ) :=
  (ContinuousLinearMap.fst ℝ X ℝ).prod (r • ContinuousLinearMap.snd ℝ X ℝ)

theorem stretch_apply (r : ℝ) (p : X × ℝ) : stretch r p = (p.1, r * p.2) := rfl

theorem norm_stretch (k : ℕ) : ‖stretch (b k)‖ ≤ 2 ^ k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  have hb : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rw [stretch_apply, Prod.norm_def, Prod.norm_def, b_eq]
  simp only [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)]
  exact max_le ((le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) hb))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

private def component (p : X × ℝ) (s : Bool) : X × ℝ :=
  if s then (0, p.2) else (p.1, 0)

private theorem expand_stretch {m : ℕ} (M : (X × ℝ) [×m]→L[ℝ] E)
    (v : Fin m → X × ℝ) (r : ℝ) :
    M (fun i => stretch r (v i)) = ∑ σ : Fin m → Bool,
      r ^ (Finset.univ.filter fun i => σ i = true).card • M (fun i => component (v i) (σ i)) := by
  have h (i : Fin m) : stretch r (v i) =
      ∑ s : Bool, (if s then r else 1) • component (v i) s := by
    simp [stretch_apply, component, Prod.smul_mk, Prod.mk_add_mk]
  simp only [h]
  rw [M.map_sum (α := fun _ => Bool)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [M.map_smul_univ, ← Finset.prod_filter, Finset.prod_const]

private theorem stretch_moment {m : ℕ} (M : (X × ℝ) [×m]→L[ℝ] E)
    (v : Fin m → X × ℝ) :
    HasSum (fun k => a k • M (fun i => stretch (b k) (v i))) (M v) := by
  let w (σ : Fin m → Bool) := M (fun i => component (v i) (σ i))
  let p (σ : Fin m → Bool) := (Finset.univ.filter fun i => σ i = true).card
  have he : M v = ∑ σ, w σ := by
    simpa [stretch_apply, w] using expand_stretch M v 1
  have hs (σ : Fin m → Bool) :
      HasSum (fun k => (a k * b k ^ p σ) • w σ) (w σ) := by
    simpa using (moment (p σ)).smul_const (w σ)
  rw [he]
  simp only [expand_stretch, Finset.smul_sum, smul_smul]
  exact hasSum_sum (f := fun σ k => (a k * b k ^ p σ) • w σ) fun σ _ => hs σ

def scaled (H : X × ℝ → E) (k : ℕ) : X × ℝ → E := a k • (H ∘ stretch (b k))

def series (H : X × ℝ → E) (p : X × ℝ) : E := ∑' k, scaled H k p

theorem smooth_scaled (h : ContDiff ℝ ∞ H) (k : ℕ) : ContDiff ℝ ∞ (scaled H k) :=
  (h.comp (stretch (b k)).contDiff).const_smul _

theorem scaled_deriv (h : ContDiff ℝ ∞ H) (m k : ℕ) (p : X × ℝ) :
    iteratedFDeriv ℝ m (scaled H k) p =
      a k • (iteratedFDeriv ℝ m H (stretch (b k) p)).compContinuousLinearMap
        (fun _ => stretch (b k)) := by
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [scaled, iteratedFDeriv_const_smul_apply
    ((h.comp (stretch (b k)).contDiff).of_le hm).contDiffAt,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ h _ hm]

theorem scaled_bound (h : ContDiff ℝ ∞ H) (hs : HasCompactSupport H) :
    ∃ v : ℕ → ℕ → ℝ, (∀ m, Summable (v m)) ∧
      ∀ m k p, ‖iteratedFDeriv ℝ m (scaled H k) p‖ ≤ v m k := by
  choose C hC using fun m => (hs.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
    (h.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
  refine ⟨fun m k => |a k| * ((2:ℝ)^k)^m * C m, fun m => (summable_abs m).mul_right _,
    fun m k p => ?_⟩
  dsimp only
  rw [scaled_deriv h, norm_smul, Real.norm_eq_abs, mul_assoc, mul_comm _ (C m)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (hC m _) (pow_le_pow_left₀ (norm_nonneg _) (norm_stretch k) m)
    (by positivity) ((norm_nonneg _).trans (hC m p))

variable [CompleteSpace E]

theorem smooth_series (h : ContDiff ℝ ∞ H) (hs : HasCompactSupport H) :
    ContDiff ℝ ∞ (series H) := by
  obtain ⟨v, hv, hb⟩ := scaled_bound h hs
  exact contDiff_tsum (smooth_scaled h) (v := v) (fun m _ => hv m) (fun m k p _ => hb m k p)

theorem series_matches (h : ContDiff ℝ ∞ H) (hs : HasCompactSupport H) (m : ℕ) (x : X) :
    iteratedFDeriv ℝ m (series H) (x, 0) = iteratedFDeriv ℝ m H (x, 0) := by
  obtain ⟨v, hv, hb⟩ := scaled_bound h hs
  have hsum : Summable (fun k => iteratedFDeriv ℝ m (scaled H k) (x, 0)) :=
    Summable.of_norm_bounded (hv m) (fun k => hb m k (x, 0))
  unfold series
  rw [iteratedFDeriv_tsum_apply (smooth_scaled h) (v := v)
    (fun m _ => hv m) (fun m k p _ => hb m k p) (le_top (a := (m : ℕ∞)))]
  ext v'
  rw [← ContinuousMultilinearMap.apply_apply, ContinuousLinearMap.map_tsum _ hsum]
  simp only [ContinuousMultilinearMap.apply_apply, scaled_deriv h,
    smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    show ∀ k, stretch (b k) (x, 0) = (x, 0) by simp [stretch_apply]]
  exact (stretch_moment _ v').tsum_eq

theorem smooth_reflection (h : ContDiff ℝ ∞ H) (hs : HasCompactSupport H) :
    ContDiff ℝ ∞ (join H (series H)) :=
  smooth_join h (smooth_series h hs) (fun m x => (series_matches h hs m x).symm)

end Curvature.Extension.Ball
