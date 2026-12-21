import Curvature.Weighted.GeometricOps.Laplace
import Curvature.Sobolev.Ball

/-!
# Absolute integrability of the scalar weak equation

On each compact set the ball Sobolev inequality gives the local
sixth power by a finite covering. The potential term uses exponents
3/2, 6, 6. Only the test support needs bounds for the metric.

See `st:weighted-elliptic-a:geometric-ops`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted

variable {Ω : Region}

theorem LocalSobolev.six_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u : X → E}
    (hu : LocalSobolev Ω 1 u) : Green.LocalLp volume Ω 6 u := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have he : LocallyIntegrableOn (fun x => ‖u x‖ ^ (6:ℝ≥0∞).toReal) (Ω : Set X) volume := by
    intro x hx
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
    have hle : Sobolev.Ball.region x r ≤ Ω :=
      (show Metric.ball x r ⊆ (Ω : Set X) from Metric.ball_subset_closedBall.trans hsub)
    have hμ := Measure.restrict_mono_set (volume : Measure X)
      (Metric.ball_subset_closedBall (x := x) (ε := r))
    have h₀ := (hu.localL2 _ hsub (isCompact_closedBall _ _)).mono_measure hμ
    have h₁ := (hu.gradient_local _ hsub (isCompact_closedBall _ _)).mono_measure hμ
    have hw : Sobolev.HasWeakGradient (Sobolev.Ball.region x r) u (gradient Ω u) :=
      ⟨hu.localL2.locallyIntegrable.mono_set hle,fun i => (hu.first_weak i).restrict hle⟩
    exact ⟨Metric.ball x r,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr),
      (Sobolev.Ball.first_order hr h₀ h₁ hw).1.1.integrable_norm_rpow (by norm_num) (by simp)⟩
  intro K hk hc
  exact (integrable_norm_rpow_iff (hu.localL2 K hk hc).1 (by norm_num) (by simp)).mp
    (he.integrableOn_compact_subset hk hc)

namespace Geometric
open RicciCoordinates (Mat density part)

variable {g : X → Mat 3} {V f u : X → ℝ} (hg : Metric Ω g)

theorem differential_zero {φ : X → ℝ} {x : X} (hx : x ∉ tsupport φ) :
    differential φ x = 0 := by
  apply PiLp.ext
  intro j
  change fderiv ℝ φ x (RicciCoordinates.axis j) = 0
  rw [fderiv_of_notMem_tsupport ℝ hx]
  rfl

include hg

theorem Metric.integrable_of_compact {K : Set X} (hk : K ⊆ (Ω : Set X)) (hc : IsCompact K)
    {w : X → ℝ} (hw : IntegrableOn w K volume) (hz : ∀ x ∉ K, w x = 0) :
    Integrable w (measure Ω g) := by
  apply (hg.integrable_iff w).mpr
  apply Integrable.mono_measure _ (Measure.restrict_le_self (s := (Ω : Set X)) (μ := volume))
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K) _ (by
    intro x hx
    rw [hz x hx,mul_zero])
  have hd := hg.one.density_regular.continuousOn.mono hk
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hd
  exact hw.bdd_mul (hd.aestronglyMeasurable hc.measurableSet)
    ((ae_restrict_mem hc.measurableSet).mono fun _ hx => hC _ hx)

theorem Metric.pair_integrable (hu : LocalSobolev Ω 1 u) (φ : 𝓓(Ω,ℝ)) :
    Integrable (fun x => pair g x (gradient Ω u x) (differential φ x)) (measure Ω g) := by
  let K := tsupport φ
  have hk : K ⊆ (Ω : Set X) := φ.tsupport_subset
  have hc : IsCompact K := φ.hasCompactSupport
  refine hg.integrable_of_compact hk hc ?_ ?_
  · have hdu := hu.gradient_local K hk hc
    have hdφ (j : Fin 3) : MemLp (part j (φ : X → ℝ)) 2 (volume.restrict K) :=
      Sobolev.memLp_two_of_continuousOn
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn hk hc
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    have hi : MemLp (fun x => (g x)⁻¹ i j * gradient Ω u x i) 2 (volume.restrict K) :=
      (hdu.eval_piLp i).mul' (bounded_on_compact (hg.inverse_continuous i j) hk hc)
    exact hi.integrable_mul (hdφ j)
  · intro x hx
    simp [pair,differential_zero hx]

theorem Metric.potential_integrable (hV : Green.LocalLp volume Ω (3/2) V)
    (hu : LocalSobolev Ω 1 u) (φ : 𝓓(Ω,ℝ)) :
    Integrable (fun x => V x * u x * φ x) (measure Ω g) := by
  let K := tsupport φ
  have hk : K ⊆ (Ω : Set X) := φ.tsupport_subset
  have hc : IsCompact K := φ.hasCompactSupport
  refine hg.integrable_of_compact hk hc ?_ (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero])
  haveI : ENNReal.HolderTriple 6 6 3 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  haveI : ENNReal.HolderTriple (3/2) 3 1 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have ht : MemLp (φ : X → ℝ) 6 (volume.restrict K) :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hp : MemLp (fun x => u x * φ x) 3 (volume.restrict K) :=
    ht.mul' (hu.six_local K hk hc)
  simp_rw [mul_assoc]
  exact (hV K hk hc).integrable_mul hp

theorem Metric.source_integrable (hf : LocalL2 Ω f) (φ : 𝓓(Ω,ℝ)) :
    Integrable (fun x => f x * φ x) (measure Ω g) := by
  let K := tsupport φ
  have hk : K ⊆ (Ω : Set X) := φ.tsupport_subset
  have hc : IsCompact K := φ.hasCompactSupport
  refine hg.integrable_of_compact hk hc ?_ (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero])
  have ht : MemLp (φ : X → ℝ) 2 (volume.restrict K) :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  exact (hf K hk hc).integrable_mul ht

theorem Metric.integrable_test (hV : Green.LocalLp volume Ω (3/2) V) (hf : LocalL2 Ω f)
    (hu : LocalSobolev Ω 1 u) (φ : 𝓓(Ω,ℝ)) :
    Integrable (integrand Ω g V f u φ) (measure Ω g) :=
  ((hg.pair_integrable hu φ).add (hg.potential_integrable hV hu φ)).sub
    (hg.source_integrable hf φ)

end Geometric
end Curvature.Weighted
