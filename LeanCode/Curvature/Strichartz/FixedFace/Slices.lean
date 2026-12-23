import Curvature.ProductSlab.Completed.VolumeForcing
import Curvature.Strichartz.FixedFace.Data

/-!
# Chart comparisons and the slice realization

Lemma `st:fd149-1:chart-norms`. The coordinate density `ρ = √det g` of the slices and the density
`nρ` of `dV` are bounded above and below by powers of `Λ`, and `|D_xG| ≤ √Λ|dG|` for the frame
length of the differential of a smooth complex function on a slice. A smooth function in `L²(dx)`
with `dG ∈ L²(dμ_t)` represents a class of `Ḣ¹(dx)` with the classical gradient, and its norm in
`L⁶(dx)` is at most `4/√3` times the norm of the gradient.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Matrix
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space)
open Chart (gram)
open Optical.NormalizedPhase.Interval
open ProductSlab (Data Framed Window)
open Restart.Completed (HomOne arr axes length pair_frame density leafVolume eLpNorm_length)
open _root_.Curvature.Sobolev (S₃ classicalGradient hasWeakDeriv_of_contDiffOn axis Gradient)
open _root_.Curvature.Sobolev.Homogeneous (DotH1 h1_l6)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Cut

variable {S : ℝ} (D : Framed S) (W : Window S)

/-- The coordinate density `ρ(t,x) = √det g(t,x)`. -/
def rho (q : W.J × Space) : ℝ := √(gram (D.form W q.1 q.2) (axes 3)).det

/-- The length `|dG| = (∑ᵢ|e_iG|²)^{1/2}` of the frame differential on the slice at time t. -/
def slopeLen (t : W.J) (G : Space → ℂ) (x : Space) : ℝ :=
  √(∑ i, ‖fderiv ℝ G x (D.leg W i (t,x))‖ ^ 2)

/-- Orthonormality of the frame gives `|dG|² = g^{ij}∂_iG ∂_jḠ`. -/
theorem slopeLen_eq (t : W.J) (G : Space → ℂ) (x : Space) :
    slopeLen D W t G x = length (D.form W t x) (fderiv ℝ G x) := by
  obtain ⟨b,hb,ho⟩ := D.exists_legs W (t,x)
  rw [length,pair_frame ho,slopeLen]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => by
    rw [hb i,real_inner_self_eq_norm_sq])

variable {D W} {lam K : ℝ} (hc : D.Cut W lam K)
include hc

theorem rho_eq (q : W.J × Space) : rho D W q = D.density W q := by
  have hd := (hc.elliptic D W q.1 q.2).det_bounds.1
  have hl : 0 < lam := zero_lt_one.trans_le hc.one_le_lam
  rw [D.density_form W q]
  change _ = √|_|
  rw [abs_of_nonneg]
  · rfl
  · exact (pow_pos (inv_pos.mpr hl) 3).le.trans hd

/-- The slice measures are `dμ_t = ρ dx` and the volume is `dV = nρ dt dx`. -/
theorem density_measures : (∀ t : W.J, D.μ (D.time W t) =
      volume.withDensity fun x => ENNReal.ofReal (rho D W (t,x))) ∧
    D.vol W = (W.dt.prod volume).withDensity fun q => ENNReal.ofReal (D.n W q * rho D W q) := by
  constructor
  · intro t
    rw [D.μ_eq W t]
    simp only [rho_eq hc]
  · rw [D.vol_eq W]
    simp only [rho_eq hc]

/-- `Λ^{-3/2} ≤ ρ ≤ Λ^{3/2}` and `½Λ^{-3/2} ≤ nρ ≤ Λ^{3/2}`. -/
theorem density_bounds (q : W.J × Space) :
    rho D W q ∈ Icc (lam ^ (-(3/2):ℝ)) (lam ^ (3/2:ℝ)) ∧
      D.n W q * rho D W q ∈ Icc (1 / 2 * lam ^ (-(3/2):ℝ)) (lam ^ (3/2:ℝ)) := by
  have hl : 0 < lam := zero_lt_one.trans_le hc.one_le_lam
  have hp : 0 < lam ^ (3/2:ℝ) := Real.rpow_pos_of_pos hl _
  have hd := (hc.elliptic D W q.1 q.2).density_bounds
  rw [← D.density_form W q,← rho_eq hc q] at hd
  obtain ⟨h₁,h₂⟩ := hd
  obtain ⟨h₃,h₄⟩ := hc.lapse q
  have hr : 0 < rho D W q := pos_of_mul_pos_right (zero_lt_one.trans_le h₁) hp.le
  have h₅ : lam ^ (-(3/2):ℝ) ≤ rho D W q := by
    rw [Real.rpow_neg hl.le]
    exact (inv_le_iff_one_le_mul₀' hp).mpr h₁
  refine ⟨⟨h₅,h₂⟩,?_,?_⟩
  · exact mul_le_mul h₃ h₅ (Real.rpow_nonneg hl.le _) (by linarith)
  · exact (mul_le_of_le_one_left hr.le h₄).trans h₂

/-- `|D_xG| ≤ √Λ|dG|`. -/
theorem gradient_le (t : W.J) (G : Space → ℂ) (x : Space) :
    ‖arr (fderiv ℝ G x)‖ ≤ √lam * slopeLen D W t G x := by
  rw [slopeLen_eq]
  exact ((hc.elliptic D W t x).length_bounds _).1

/-- The integrated form `‖D_xG‖_{L²(dx)} ≤ Λ^{5/4}‖dG‖_{L²(dμ_t)}`. -/
theorem gradient_two (t : W.J) (G : Space → ℂ) :
    eLpNorm (fun x => arr (fderiv ℝ G x)) 2 volume ≤
      ENNReal.ofReal (lam ^ (5/4:ℝ)) * eLpNorm (slopeLen D W t G) 2 (D.μ (D.time W t)) := by
  have h := (eLpNorm_length (hc.elliptic D W t) (p := 2) ENNReal.ofNat_ne_top
    (fun x => fderiv ℝ G x)).2
  rw [D.volume_form W t] at h
  rw [funext (slopeLen_eq D W t G)]
  convert h using 4
  norm_num

/-- A smooth function in `L²(dx)` with square integrable differential is a class of `Ḣ¹(dx)`. -/
theorem slice_class (t : W.J) {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (h₂ : MemLp G 2 volume)
    (hd : eLpNorm (slopeLen D W t G) 2 (D.μ (D.time W t)) < ⊤) :
    MemLp G 6 volume ∧
    eLpNorm G 6 volume ≤
      ENNReal.ofReal (4 / √3) * eLpNorm (fun x => arr (fderiv ℝ G x)) 2 volume ∧
    ∃ u : HomOne, (u.value : Space → ℂ) =ᵐ[volume] G ∧
      (u.gradient : Space → Gradient 3 ℂ) =ᵐ[volume] fun x => arr (fderiv ℝ G x) := by
  have hm : Continuous fun x => arr (fderiv ℝ G x) :=
    (Restart.Completed.arrE 3 ℂ).continuous.comp (hG.continuous_fderiv (by simp))
  have hg : MemLp (fun x => arr (fderiv ℝ G x)) 2 volume :=
    ⟨hm.aestronglyMeasurable,(gradient_two hc t G).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd)⟩
  have hw (j : Fin 3) : _root_.Curvature.Sobolev.HasWeakDeriv volume (⊤ : Opens Space) [axis j] G
      fun x => arr (fderiv ℝ G x) j :=
    hasWeakDeriv_of_contDiffOn (hG.of_le (by simp)).contDiffOn (axis j)
  exact h1_l6 ℂ h₂ hw (memLp_piLp_iff.mp hg)

end Cut

namespace WaveData

variable {S : ℝ} {D : Data S} {Λ K ε M η : ℝ}

/-- Lemma `st:fd149-1:chart-norms`. Here `ρ = √det g`, `dμ_t = ρ dx` and `dV = nρ dt dx`. -/
theorem chart_norms (h : WaveData D Λ K ε M η) :
    (∀ t : D.full.J, D.μ (D.time D.full t) =
      volume.withDensity fun x => ENNReal.ofReal (rho D.toFramed D.full (t,x))) ∧
    (D.vol D.full = (D.full.dt.prod volume).withDensity
      fun q => ENNReal.ofReal (D.n D.full q * rho D.toFramed D.full q)) ∧
    (∀ q, rho D.toFramed D.full q ∈ Icc (Λ ^ (-(3/2):ℝ)) (Λ ^ (3/2:ℝ))) ∧
    (∀ q, D.n D.full q * rho D.toFramed D.full q ∈
      Icc (1 / 2 * Λ ^ (-(3/2):ℝ)) (Λ ^ (3/2:ℝ))) ∧
    ∀ (t : D.full.J) (G : Space → ℂ), ContDiff ℝ ∞ G →
      (∀ x, ‖arr (fderiv ℝ G x)‖ ≤ √Λ * slopeLen D.toFramed D.full t G x) ∧
      (MemLp G 2 volume → eLpNorm (slopeLen D.toFramed D.full t G) 2 (D.μ (D.time D.full t)) < ⊤ →
        MemLp G 6 volume ∧
        eLpNorm G 6 volume ≤
          ENNReal.ofReal (4 / √3) * eLpNorm (fun x => arr (fderiv ℝ G x)) 2 volume ∧
        ∃ u : HomOne, (u.value : Space → ℂ) =ᵐ[volume] G ∧
          (u.gradient : Space → Gradient 3 ℂ) =ᵐ[volume] fun x => arr (fderiv ℝ G x)) :=
  ⟨(density_measures h.cut).1,(density_measures h.cut).2,fun q => (density_bounds h.cut q).1,
    fun q => (density_bounds h.cut q).2,fun t G hG => ⟨gradient_le h.cut t G,
      slice_class h.cut t hG⟩⟩

end WaveData
end Curvature.Strichartz.FixedFace
