import Curvature.Weighted.Elliptic.Conjugation.Radial

/-!
# Weighted multiplier coefficients of scalar profiles

On the asymptotic plateau, derivatives of the logarithmic radial
weight compensate each additional power of the radius. On the compact
remainder of the cutoff support take a bound on the actual chart
coefficient.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Sobolev (axis)
open Mixed (unitIndex derivs)

namespace Profile
variable {p : ℝ} (P : Profile p)

theorem radial_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (α : Index), degree α ≤ 2 → ∀ x : X,
      weight x ^ degree α * |derivs axis α (P.f ∘ radialLog) x| ≤ B * weight x ^ p := by
  obtain ⟨C,hC,h⟩ := P.growth
  refine ⟨4*C,by positivity,fun α hα x => ?_⟩
  have hh := h (radialLog x)
  have he : Real.exp (p * radialLog x) = weight x ^ p := by
    rw [Real.rpow_def_of_pos (weight_pos x),mul_comm]
    rfl
  rw [he] at hh
  have hn := mul_nonneg hC (Real.rpow_pos_of_pos (weight_pos x) p).le
  have hw := (radialLog_smooth.contDiffAt (x := x)).of_le
    (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2 : (2:ℕ∞ω) ≤ (∞:ℕ∞ω))
  rcases Graph.order_two_cases hα with rfl|⟨i,rfl⟩|⟨i,j,rfl⟩
  · rw [degree_zero,pow_zero,one_mul,Mixed.derivs_zero,Function.comp_apply]
    linarith [hh.1]
  · simp only [degree_unit,pow_one,mixed_one]
    rw [P.chain (hw.differentiableAt (by norm_num)),abs_mul,
      mul_left_comm]
    refine le_trans (mul_le_mul hh.2.1 (radial_first_bound x i)
      (mul_nonneg (weight_pos x).le (abs_nonneg _)) hn) ?_
    linarith
  rw [degree_step,degree_unit,show 1+1 = (2:ℕ) by rfl,
    mixed_two (P.smooth.comp radialLog_smooth).contDiffOn isOpen_univ (mem_univ x),
    P.chain₂ hw]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add,abs_mul,abs_mul,abs_mul]
  have h₁ := mul_le_mul hh.2.1 (radial_second_bound x i j)
    (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hn
  have h₂ := mul_le_mul hh.2.2
    (mul_le_mul (radial_first_bound x i) (radial_first_bound x j)
      (mul_nonneg (weight_pos x).le (abs_nonneg _)) zero_le_one)
    (mul_nonneg (mul_nonneg (weight_pos x).le (abs_nonneg _))
      (mul_nonneg (weight_pos x).le (abs_nonneg _))) hn
  linarith only [h₁,h₂]

end Profile

namespace CoreAtlas
variable (A : CoreAtlas M) {p : ℝ} (P : Profile p)

def logWeight := Real.log ∘ A.w

theorem smooth_logWeight : ContMDiff I 𝓘(ℝ,ℝ) ∞ A.logWeight :=
  fun x => (Real.contDiffAt_log.mpr (A.w_pos x).ne').comp_contMDiffAt (A.w_smooth x)

def factorFn := P.f ∘ A.logWeight

theorem smooth_factorFn : ContMDiff I 𝓘(ℝ,ℝ) ∞ (A.factorFn P) :=
  P.smooth.contMDiff.comp A.smooth_logWeight

theorem factorFn_exp (p : ℝ) (x : M) : A.factorFn (Profile.exponential p) x = A.w x ^ p := by
  rw [Real.rpow_def_of_pos (A.w_pos x),mul_comm]
  rfl

theorem chart_factor_smooth (q : A.Index) :
    ContDiffOn ℝ ∞ (A.factorFn P ∘ (A.chart q).symm) (A.chart q).target :=
  contMDiffOn_iff_contDiffOn.mp ((A.smooth_factorFn P).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (A.atlas q)))

theorem growth (q : A.Index) (α : Weighted.Index) (hα : degree α ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ A.chart q '' tsupport (A.ζ q),
      A.coordinateWeight q x ^ degree α *
        |derivs axis α (A.factorFn P ∘ (A.chart q).symm) x| ≤ C * A.coordinateWeight q x ^ p := by
  obtain ⟨B,hB,hb⟩ := P.radial_bound
  let ρ := A.coordinateWeight q
  let d := derivs axis α (A.factorFn P ∘ (A.chart q).symm)
  let F : X → ℝ := fun x => (ρ x ^ degree α * |d x|) / ρ x ^ p
  have hc := A.coordinateWeight_continuous q
  have hp (x) : 0 < ρ x ^ p := Real.rpow_pos_of_pos (A.coordinateWeight_pos q x) _
  have hd : ContinuousOn d (A.chart q).target :=
    (Mixed.smooth_derivs axis (A.chart_factor_smooth P q) (A.chart q).open_target _).continuousOn
  have hF : ContinuousOn F (A.chart q).target :=
    (((hc.pow _).continuousOn).mul hd.abs).div (hc.continuousOn.rpow_const
      fun x _ => Or.inl (A.coordinateWeight_pos q x).ne') (fun x _ => (hp x).ne')
  let K := match q with
    | .inl _ => Green.endCore A.ends (4*A.R₀) ∩ tsupport (A.ζ q)
    | .inr _ => tsupport (A.ζ q)
  have hs : K ⊆ tsupport (A.ζ q) := by
    cases q
    · exact inter_subset_right
    · exact Subset.rfl
  have hk : IsCompact K := by
    cases q with
    | inl i => exact A.compact.inter_right (isClosed_tsupport _)
    | inr j => exact A.core_compact j
  have hi := hk.image_of_continuousOn
    ((A.chart q).continuousOn.mono (hs.trans (A.support_source q)))
  obtain ⟨D,hD⟩ := hi.bddAbove_image (hF.mono ((image_mono hs).trans (A.image_target q)))
  refine ⟨max D B,hB.trans (le_max_right _ _),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  by_cases hm : y ∈ K
  · exact (div_le_iff₀ (hp _)).mp
      (le_trans (hD ⟨_,mem_image_of_mem (A.chart q) hm,rfl⟩) (le_max_left _ _))
  cases q with
  | inr j => exact (hm hy).elim
  | inl i =>
    have hsrc := A.end_support i hy
    have hr : 4*A.R₀ < ‖A.ends i y‖ :=
      not_le.mp fun h => hm ⟨(A.core_on_end i _ hsrc).mpr h,hy⟩
    have hx : 2*A.R₀ < ‖A.ends i y‖ := by linarith [A.radius]
    have he : EqOn (A.factorFn P ∘ (A.ends i).symm) (P.f ∘ radialLog)
        (exterior (2*A.R₀) : Set X) := by
      intro x hx'
      simp only [factorFn,logWeight,Function.comp_apply,
        A.w_end i x (show 2*A.R₀ < ‖x‖ from hx').le,radialLog]
    have hd' := he.eventuallyEq_of_mem ((exterior (2*A.R₀)).isOpen.mem_nhds hx)
    have hder : derivs axis α (A.factorFn P ∘ (A.ends i).symm) (A.ends i y) =
        derivs axis α (P.f ∘ radialLog) (A.ends i y) := by
      rw [Mixed.derivs_axis,Mixed.derivs_axis]
      generalize Sobolev.coordinateDirections α = l
      have hh (l : List X) : Sobolev.directional l (A.factorFn P ∘ (A.ends i).symm) =ᶠ[𝓝 (A.ends i y)]
          Sobolev.directional l (P.f ∘ radialLog) := by
        induction l with
        | nil => exact hd'
        | cons a l ih =>
          filter_upwards [ih.eventuallyEq_nhds] with x h
          simp only [Sobolev.directional,h.fderiv_eq]
      exact (hh l).eq_of_nhds
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right D B) (hp _).le)
    simpa only [← hder] using! hb α hα (A.ends i y)

end CoreAtlas
end Curvature.Weighted.Elliptic
