import Curvature.Sequence.DistanceCutoffs.Local
import Curvature.Geometry.Bochner.Manifold
import Curvature.Measure.Divergence

/-!
# Weighted local approximations

The term from differentiating the weight is measured relative to the
original function at the point. Its coefficient is the small uniform
error on the support. Away from the support the weighted function
and the two differentials vanish.

See `st:sequence:distance-cutoffs`.
-/

open Filter Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.DistanceCutoffs

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,E)

open Bundle

variable {ρ w : M → ℝ} {D L δ : ℝ} (hg : IsRiemannian 𝓘(ℝ,E) g)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem derivative_zero {p : M} (h : p ∉ tsupport ρ) :
    mvfderiv I₀ ρ p = 0 :=
  ((notMem_tsupport_iff_eventuallyEq.mp h).mfderiv_eq (I := I₀) (I' := 𝓘(ℝ,ℝ))).trans
    (mvfderiv_const (I := I₀) (0 : ℝ))

include hg

theorem differential_bound (hρ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ ρ) (hk : HasCompactSupport ρ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p : M, ∀ v, |mvfderiv I₀ ρ p v| ≤ D * Real.sqrt (g p v v) := by
  let W := gradient I₀ g ρ
  let u := fun p => Real.sqrt (g p (W p) (W p))
  have hc : Continuous u := (Bochner.smooth_energy hg.toSmoothMetric hρ).continuous.sqrt
  obtain ⟨d,hd⟩ := (show IsCompact (tsupport ρ) from hk).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max d 0,le_max_right _ _,fun p v => ?_⟩
  by_cases hp : p ∈ tsupport ρ
  · have hh := (le_abs_self (u p)).trans ((hd p hp).trans (le_max_left d 0))
    letI : RiemannianBundle (fun x : M => TangentSpace I₀ x) := hg.tangentMetric
    have H := abs_real_inner_le_norm (W p) v
    rw [hg.tangent_norm,hg.tangent_norm] at H
    rw [← hg.toSmoothMetric.gradient_pairing]
    apply le_trans _ (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _))
    have hinner : g p (W p) v = ⟪W p,v⟫ := by rw [← hg.bundleMetric_inner]; rfl
    change |g p (W p) v| ≤ _
    rw [hinner]
    exact H
  · rw [derivative_zero hp,zero_apply,abs_zero]
    positivity

theorem Patch.weighted (C : Patch g)
    (hρ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ ρ) (hk : HasCompactSupport ρ)
    (hC : tsupport ρ ⊆ C.χ.source) (hn : ∀ p, 0 ≤ ρ p)
    (hD : 0 ≤ D) (hd : ∀ p, ∀ v, |mvfderiv I₀ ρ p v| ≤ D * Real.sqrt (g p v v))
    (hL : 0 < L) (hb : ∀ p, w p ∈ Icc (0:ℝ) 1)
    (hl : ∀ x y, hg.edist x y ≠ ⊤ → |w x - w y| ≤ L * (hg.edist x y).toReal)
    (hδ : 0 < δ) :
    ∃ u : M → ℝ, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ u ∧ HasCompactSupport u ∧
      (∀ p, 0 ≤ u p ∧ u p ≤ ρ p ∧ |u p - ρ p * w p| ≤ ρ p * (2*δ)) ∧
      ∀ p v, |mvfderiv I₀ u p v - w p * mvfderiv I₀ ρ p v| ≤
        (ρ p * (2*L) + (2*δ)*D) * Real.sqrt (g p v v) := by
  obtain ⟨a,ha,ha',ha''⟩ := C.local_envelope hg hk hC hL hb hl hδ
  let u := ρ * a
  have hs : tsupport u ⊆ tsupport ρ :=
    closure_mono fun x hx => (mul_ne_zero_iff.mp hx).1
  have he (p) (hp : p ∈ tsupport ρ) : |a p - w p| ≤ 2*δ := by
    obtain ⟨h₁,_,h₂⟩ := ha' p hp
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith
  refine ⟨u,?_,IsCompact.of_isClosed_subset hk (isClosed_tsupport _) hs,?_,?_⟩
  · intro p
    by_cases hp : p ∈ tsupport ρ
    · exact (hρ p).mul (ha.contMDiffAt (C.χ.open_source.mem_nhds (hC hp)))
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hs h)))
  · intro p
    by_cases hp : p ∈ tsupport ρ
    · obtain ⟨h₁,h₂,_⟩ := ha' p hp
      refine ⟨mul_nonneg (hn _) ((hb p).1.trans h₁),
        mul_le_of_le_one_right (hn _) h₂,?_⟩
      change |ρ p * a p - ρ p * w p| ≤ _
      rw [← mul_sub,abs_mul,abs_of_nonneg (hn p)]
      exact mul_le_mul_of_nonneg_left (he p hp) (hn p)
    · simp [u,image_eq_zero_of_notMem_tsupport hp]
  · intro p v
    by_cases hp : p ∈ tsupport ρ
    · have h₁ := (hρ p).mdifferentiableAt (by simp)
      have h₂ := (ha.contMDiffAt (C.χ.open_source.mem_nhds (hC hp))).mdifferentiableAt (by simp)
      rw [show u = ρ * a from rfl,mvfderiv_mul h₁ h₂,add_apply,smul_apply,smul_apply,
        smul_eq_mul,smul_eq_mul,add_sub_assoc,← sub_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (hn p),add_mul,mul_assoc (ρ p) (2*L),mul_assoc (2*δ) D]
      exact add_le_add (mul_le_mul_of_nonneg_left (ha'' p hp v) (hn p))
        (mul_le_mul (he p hp) (hd p v) (abs_nonneg _) (by positivity))
    · rw [derivative_zero hp,derivative_zero (show p ∉ tsupport u from fun h => hp (hs h)),
        zero_apply,mul_zero,sub_zero,abs_zero,image_eq_zero_of_notMem_tsupport hp]
      positivity

end Curvature.Sequence.DistanceCutoffs
