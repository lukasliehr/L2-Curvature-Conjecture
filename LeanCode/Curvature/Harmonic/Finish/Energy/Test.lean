import Curvature.Harmonic.Finish.Energy.Regular

/-!
# Testing the differentiated equation

For `st:fd019-3:finish-chart`, the gradient at each ordered word is
itself the gradient of an energy element. After extension by density,
testing with that element gives constant one in the L² estimate.
The square-sum estimate counts every ordered pair.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic.Finish.Energy
open Sobolev Extension.Ball.Density
open Elliptic (Point Index DotH1)
open Elliptic.QuotientEnergy Elliptic.GradientEstimates

variable {v : DotH1 ℝ ℝ} {U F : X → X}

theorem word_energy (hv : ∀ m, HasL2Partials m v.gradient) (hU : ContDiff ℝ ∞ U)
    (hu : U =ᵐ[volume] v.gradient) (l : List (Fin 3)) :
    ∃ w : DotH1 ℝ ℝ, directional (l.map axis) U =ᵐ[volume] w.gradient := by
  let α := Sobolev.multiplicity l
  obtain ⟨w,_,hw⟩ := derivative_energy hv α
  have he := (smooth_weak hU (l.map axis)).congr (ae_restrict_of_ae hu) EventuallyEq.rfl
  have hd := (he.perm (coordinateDirections_perm l)).unique
    (jet_weak (hv (Weighted.degree α)) (α := α) le_rfl)
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hd
  exact ⟨w,hd.trans hw⟩

private theorem tested (hu : MemLp U 2 volume) (hf : MemLp F 2 volume)
    (hw : ∃ w : DotH1 ℝ ℝ, U =ᵐ[volume] w.gradient)
    (he : ∀ φ : Elliptic.Test ⊤, (∫ x, ⟪(U + F) x,classicalGradient φ x⟫) = 0) :
    n₂ U ≤ n₂ F := by
  obtain ⟨w,hw⟩ := hw
  have hz : (∫ x, ⟪(U+F) x,U x⟫) = 0 := by
    refine Eq.trans ?_ (extend_test_identity (hu.add hf) he w)
    exact integral_congr_ae (hw.mono fun _ hx => congrArg (fun z => ⟪_,z⟫) hx)
  rw [pair_add hu hf hu] at hz
  have hself : (∫ x, ⟪U x,U x⟫) = n₂ U ^ 2 := by
    rw [pair_class hu hu,real_inner_self_eq_norm_sq,Lp.norm_toLp]
    rfl
  rw [hself] at hz
  rcases (n₂_nonneg U).eq_or_lt with h|h
  · rw [← h]
    exact n₂_nonneg _
  · apply le_of_mul_le_mul_right _ h
    rw [← sq,eq_neg_of_add_eq_zero_left hz]
    exact (neg_le_abs _).trans (cauchy hf hu)

/-- No order-dependent coefficient bounds enter this estimate. -/
theorem word_bound (hv : ∀ m, HasL2Partials m v.gradient) (hU : ContDiff ℝ ∞ U)
    (hu : U =ᵐ[volume] v.gradient) (hF : ContDiff ℝ ∞ F) (hk : HasCompactSupport F)
    (he : ∀ φ : Elliptic.Test ⊤, (∫ x, ⟪(U + F) x,classicalGradient φ x⟫) = 0)
    (l : List (Fin 3)) :
    n₂ (directional (l.map axis) U) ≤ n₂ (directional (l.map axis) F) := by
  have hw := word_energy hv hU hu l
  obtain ⟨w,hw'⟩ := hw
  have hm := (Lp.memLp w.gradient).ae_eq hw'.symm
  have hf : MemLp (directional (l.map axis) F) 2 volume :=
    (directional_contDiff hF _).continuous.memLp_of_hasCompactSupport (compact_directional hF hk _)
  apply tested hm hf ⟨w,hw'⟩
  intro φ
  have hd : HasWeakDeriv volume ⊤ (l.map axis) (U + F)
      (directional (l.map axis) U + directional (l.map axis) F) :=
    (smooth_weak hU _).add (smooth_weak hF _)
  rw [derivative_pair hd, he, mul_zero]

theorem ordered (hU : ContDiff ℝ ∞ U)
    (hm : ∀ l : List (Fin 3), MemLp (directional (l.map axis) U) 2 volume) :
    OrderedData ⊤ 2 2 U (D₁ U) (D₂ U) := by
  have h₀ : MemLp U 2 volume := hm []
  have h₁ : MemLp (D₁ U) 2 volume := memLp_piLp_iff.mpr fun i => hm [i]
  have he (i j : Index) : directional [axis i,axis j] U = fun x => D₂ U x i j :=
    funext fun _ => H_apply hU.contDiffAt (axis i) (axis j)
  have h₂ : MemLp (D₂ U) 2 volume := memLp_piLp_iff.mpr fun i => memLp_piLp_iff.mpr
    fun j => by rw [← he]; exact hm [i,j]
  refine ⟨h₀.restrict _,h₁.restrict _,h₂.restrict _,fun _ => Elliptic.classical_weak_gradient hU,
    fun _ i j => ?_⟩
  rw [← he]
  exact smooth_weak hU _

theorem h2_bound (hU : ContDiff ℝ ∞ U) (hF : ContDiff ℝ ∞ F)
    (du : OrderedData ⊤ 2 2 U (D₁ U) (D₂ U))
    (df : OrderedData ⊤ 2 2 F (D₁ F) (D₂ F))
    (h : ∀ l : List (Fin 3),
      n₂ (directional (l.map axis) U) ≤ n₂ (directional (l.map axis) F)) :
    h2 univ U ≤ h2 univ F := by
  have hu₁ : MemLp (D₁ U) 2 volume := by simpa using du.first
  have hf₁ : MemLp (D₁ F) 2 volume := by simpa using df.first
  have hu₂ : MemLp (D₂ U) 2 volume := by simpa using du.second
  have hf₂ : MemLp (D₂ F) 2 volume := by simpa using df.second
  have hs (l) := pow_le_pow_left₀ (n₂_nonneg _) (h l) 2
  have hg : n₂ (D₁ U) ^ 2 ≤ n₂ (D₁ F) ^ 2 := by
    rw [n₂,n₂,Elliptic.form_l2_sq _ hu₁,Elliptic.form_l2_sq _ hf₁]
    exact Finset.sum_le_sum fun i _ => hs [i]
  have ht : n₂ (D₂ U) ^ 2 ≤ n₂ (D₂ F) ^ 2 := by
    rw [n₂,n₂,Elliptic.hessian_l2_sq _ hu₂,Elliptic.hessian_l2_sq _ hf₂]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have he (G : X → X) (hG : ContDiff ℝ ∞ G) :
        (fun x => D₂ G x i j) = directional [axis i,axis j] G :=
      funext fun _ => (H_apply hG.contDiffAt (axis i) (axis j)).symm
    rw [he U hU,he F hF]
    exact hs [i,j]
  apply (ENNReal.toReal_le_toReal (h2_finite du).ne (h2_finite df).ne).mp
  change (h2 ((⊤ : Sobolev.Ball.Region) : Set X) U).toReal ≤
    (h2 ((⊤ : Sobolev.Ball.Region) : Set X) F).toReal
  rw [h2_toReal_eq_Q du,h2_toReal_eq_Q df]
  simp only [Sobolev.Ball.Q, if_pos (by decide : 1 ≤ 2), if_pos le_rfl,
    Sobolev.Ball.size,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
  exact Real.sqrt_le_sqrt (add_le_add (add_le_add (hs []) hg) ht)

end Curvature.Harmonic.Finish.Energy
