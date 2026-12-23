import Curvature.Aggregation.PhaseTransport.Transport
import Curvature.Aggregation.PhaseTransport.Energy

/-!
# Energy derivative along the centre generator

Lemma `st:aggregation:phase`. For a jointly smooth symbol `J`, a bounded Borel angular weight `η`
and a datum `h` on the annulus, `wave` is `U = A_{ηJw^{⊗k}}h` and `rate` is
`V = 𝖡_ν^{[k]}U + F`. The tensors are lowered with the spacetime metric. This commutes with the
connection and does not change the pairing with the spatial tensor `U`. The weight enters through
the datum `ηh`, which is the same integral.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PhaseTransport

open Spectral
open Angular (Space Sphere ChartPlane)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.ClosedData (coords)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} {P : PositivePhase D ChartPlane (univ : Set Sphere)} {r : ℕ}
    {Λ : ℝ} {ν : Sphere} {G : ℝ × M → Sphere → ℝ} {Q : Set Space} {h : Space → ℂ}

/-- `U` has only spatial components. -/
theorem wave_spatial {p : ℝ × M} (hp : p.1 ∈ J.carrier) (hG : P.JointFunction G) (d : Datum Q h)
    (hQ : Support Q) {m : Fin r → ℝ × E} (hm : ∃ i, m i = D.T p) : wave P Λ ν G h p m = 0 := by
  obtain ⟨i,hi⟩ := hm
  have h1 : wave P Λ ν G h p m = synthesis (fun θ => P.u (p.1,p.2,θ))
      (fun θ => cx (kernel P Λ ν G p θ) m) h :=
    synthesis_map (value m) (fibre_integrable P d hQ
      (cx.continuous.comp (tensor_fibre (joint_kernel P Λ ν hG) hp)) hp)
  have h2 (θ : Sphere) : cx (kernel P Λ ν G p θ) m = 0 := by
    have h3 : slope P Λ ν p θ (m i) = 0 := by
      rw [hi,slope,normalIncrement,map_smul,smul_apply,
        (gap_identities (P := P) hp (mem_univ θ) (mem_univ ν)).1,smul_zero]
    have h4 : prodCov (fun _ : Fin r => slope P Λ ν p θ) m = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h3
    change ((G p θ * prodCov (fun _ : Fin r => slope P Λ ν p θ) m : ℝ) : ℂ) = 0
    rw [h4,mul_zero,Complex.ofReal_zero]
  rw [h1]
  simp only [h2]
  rw [synthesis]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin,Pi.zero_apply]
  · simp only [integrand_apply _ _ _ hξ,smul_zero,Pi.zero_apply]

/-- **Energy derivative along the centre generator.** The fields `U` and `V` are continuous on the
closed slab in every chart. At interior times `U` is differentiable and `𝐃_{n L_ν}U = V`. Along
every integral curve of `n L_ν`, in the time interior, `d/dt |U|² = 2 Re ⟨V,U⟩` in the observer
metric. -/
theorem phase (P : PositivePhase D ChartPlane (univ : Set Sphere)) (ν : Sphere) (hΛ : 1 ≤ Λ)
    (r : ℕ) {η : Sphere → ℝ} (hη : Measurable η) (hC : ∃ C, ∀ θ, |η θ| ≤ C)
    (d : Datum (annulus Λ) h) (hG : P.JointFunction G) :
    (∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M,
      ContinuousOn (repC χ (wave (r := r) P Λ ν G (angularMul η h))) (region J χ) ∧
      ContinuousOn (repC χ (rate (r := r) P Λ ν G (angularMul η h))) (region J χ)) ∧
    (∀ p : ℝ × M, p.1 ∈ interior J.carrier →
      DifferentiableAt ℝ (repC (preferred p) (wave (r := r) P Λ ν G (angularMul η h)))
        (coords (preferred p) p) ∧
      covC D p (wave (r := r) P Λ ν G (angularMul η h)) (D.n p • P.L p ν) =
        rate P Λ ν G (angularMul η h) p) ∧
    ∀ (γ : ℝ → ℝ × M) (t : ℝ), (γ t).1 ∈ interior J.carrier →
      HasMFDerivAt 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (D.n (γ t) • P.L (γ t) ν)) →
      HasDerivAt (fun s => size D (γ s) (wave (r := r) P Λ ν G (angularMul η h) (γ s)) ^ 2)
        (2 * (hermitian D (γ t) (rate (r := r) P Λ ν G (angularMul η h) (γ t))
          (wave (r := r) P Λ ν G (angularMul η h) (γ t))).re) t := by
  obtain ⟨C,hC⟩ := hC
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hQ := annulus_support hΛ0
  have d' := (d.angularMul hη hC).1
  refine ⟨fun χ hχ => wave_continuousOn hΛ0 hG d' hQ hχ,
    fun p hp => wave_transport hΛ0 hG d' hQ hp,fun γ t ht hγ => ?_⟩
  obtain ⟨h1,h2⟩ := wave_transport (r := r) (ν := ν) hΛ0 hG d' hQ ht
  rw [← h2]
  exact size_curve P ν ht h1 (fun q hq m hm => wave_spatial hq hG d' hQ hm) hγ

end Curvature.Aggregation.PhaseTransport
