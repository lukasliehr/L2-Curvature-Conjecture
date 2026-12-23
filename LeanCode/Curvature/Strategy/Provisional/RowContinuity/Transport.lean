import Curvature.Optical.Buffer.Angular.PhaseBox
import Curvature.Optical.PhaseSlab.Expansion
import Curvature.Optical.PhaseSlab.SliceGradient
import Curvature.Strategy.Provisional.Broad
import Curvature.TransportCap.Expansion

/-!
# The trace and the null lapse along the rays

For `st:fd152-4:row-continuity`. The rays of a face are the curves with the velocity
`∂_t + nV = nL`. Along them `∂_tτ = -n(|χ|² + dτ)` and `∂_t(b-1) = -nbd`, up to both caps. In an
orthonormal pair of the screen `τ² = (χ₁₁+χ₂₂)² ≤ 2|χ|²`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (tau joint_b joint_slab joint_tau)

variable {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {c t : ℝ} {γ : ℝ → Space}

namespace RowContinuity

/-- The square of the length of `χ` in an orthonormal frame of the screen. -/
theorem chi_frame {p : Event} (hp : p.1 ∈ Icc 0 S) {e : Fin 2 → ℝ × Space}
    (he : PhaseSlab.ScreenFrame (T.phase σ) p θ e) :
    (T.phase σ).size p θ (chiField T σ θ p) ^ 2 =
      ∑ B, ∑ C, ((T.phase σ).jet p θ).chi (e B) (e C) ^ 2 := by
  have hl := (T.phase σ).laws hp (mem_univ θ)
  have hs : (T.phase σ).ScreenPair p θ e :=
    ⟨fun a => ⟨(hl.symm _ _).trans (he.mem a).1,(hl.symm _ _).trans (he.mem a).2⟩,he.ortho⟩
  have h : (T.phase σ).size p θ (chiField T σ θ p) =
      frameLength e (two ((T.phase σ).jet p θ).chi) := hs.size hp (mem_univ θ) _
  rw [h,frameLength_two,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg
    fun _ _ => sq_nonneg _)]

/-- `|χ|²` is the trace of the square of `χ`. -/
theorem chi_trace {p : Event} (hp : p.1 ∈ Icc 0 S) :
    trace (T.slab.metric p) (T.slab.mul p ((T.phase σ).jet p θ).chi ((T.phase σ).jet p θ).chi) =
      (T.phase σ).size p θ (chiField T σ θ p) ^ 2 := by
  obtain ⟨e,he⟩ := PhaseSlab.exists_frame (T.phase σ) hp (mem_univ θ)
  rw [chi_frame hp he]
  exact TransportCap.trace_frame hp (mem_univ θ) he

/-- `τ² ≤ 2|χ|²`. -/
theorem trace_sq_le {p : Event} (hp : p.1 ∈ Icc 0 S) :
    tau (T.phase σ) p θ ^ 2 ≤ 2 * (T.phase σ).size p θ (chiField T σ θ p) ^ 2 := by
  obtain ⟨e,he⟩ := PhaseSlab.exists_frame (T.phase σ) hp (mem_univ θ)
  rw [chi_frame hp he,he.tau hp (mem_univ θ)]
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg (((T.phase σ).jet p θ).chi (e 0) (e 0) -
    ((T.phase σ).jet p θ).chi (e 1) (e 1)),sq_nonneg (((T.phase σ).jet p θ).chi (e 0) (e 1)),
    sq_nonneg (((T.phase σ).jet p θ).chi (e 1) (e 0))]

/-- `|τ| ≤ 2|χ|`. -/
theorem trace_le {p : Event} (hp : p.1 ∈ Icc 0 S) :
    |tau (T.phase σ) p θ| ≤ 2 * (T.phase σ).size p θ (chiField T σ θ p) := by
  have h₀ : 0 ≤ (T.phase σ).size p θ (chiField T σ θ p) := PositivePhase.size_nonneg _ _
  refine abs_le_of_sq_le_sq ((trace_sq_le hp).trans ?_) (by positivity)
  nlinarith [sq_nonneg ((T.phase σ).size p θ (chiField T σ θ p))]

/-- The derivative of a smooth function of the slab along a ray. -/
theorem ray_deriv (hγ : IsRay T σ θ c γ) (ht : t ∈ Icc 0 S) {f : Event → ℝ}
    (hf : SmoothFunction (Time.Domain.closedInterval T.pos) Space f) :
    HasDerivWithinAt (fun s => f (s,γ s)) (T.slab.n (t,γ t) *
      diff (Time.Domain.closedInterval T.pos) f (t,γ t) ((T.phase σ).L (t,γ t) θ)) (Icc 0 S) t := by
  have h₁ : HasFDerivWithinAt f (diff (E := Space) (Time.Domain.closedInterval T.pos) f (t,γ t))
      (Slab.side (Time.Domain.closedInterval T.pos).carrier Space) (t,γ t) :=
    ((Buffer.function_contDiff hf).differentiableOn (by simp) (t,γ t)
      ⟨ht,mem_univ _⟩).hasFDerivWithinAt
  have hm : MapsTo (fun s => (s,γ s)) (Icc 0 S)
      (Slab.side (Time.Domain.closedInterval T.pos).carrier Space) := fun s hs => ⟨hs,mem_univ _⟩
  have h₂ := HasFDerivWithinAt.comp_hasDerivWithinAt t h₁ (hγ.generator ht) hm
  rwa [map_smul,smul_eq_mul] at h₂

/-- `∂_tτ = -n(|χ|² + dτ)` along the rays, up to both caps. -/
theorem trace_deriv (hγ : IsRay T σ θ c γ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => tau (T.phase σ) (s,γ s) θ) (-(T.slab.n (t,γ t) *
      ((T.phase σ).size (t,γ t) θ (chiField T σ θ (t,γ t)) ^ 2 +
        ((T.phase σ).jet (t,γ t) θ).d * tau (T.phase σ) (t,γ t) θ))) (Icc 0 S) t := by
  have h := ray_deriv hγ ht (joint_slab (joint_tau (T.phase σ)) (mem_univ θ))
  have he := TransportCap.tau_trace (P := T.phase σ) T.vacuum (p := (t,γ t)) ht (mem_univ θ)
  rw [chi_trace (p := (t,γ t)) ht] at he
  rw [he] at h
  refine h.congr_deriv ?_
  ring

/-- `∂_t(b-1) = -nbd` along the rays, up to both caps. -/
theorem lapse_deriv (hγ : IsRay T σ θ c γ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => T.b σ (s,γ s) θ) (-(T.slab.n (t,γ t) * (T.b σ (t,γ t) θ *
      ((T.phase σ).jet (t,γ t) θ).d))) (Icc 0 S) t := by
  have h := ray_deriv hγ ht (joint_slab (joint_b (P := T.phase σ)) (mem_univ θ))
  rw [TransportCap.lapse_transport (P := T.phase σ) (p := (t,γ t)) ht (mem_univ θ),
    T.phase_b (p := (t,γ t)) ht] at h
  refine (h.congr (fun s hs => (T.phase_b (p := (s,γ s)) hs).symm)
    (T.phase_b (p := (t,γ t)) ht).symm).congr_deriv ?_
  ring

end RowContinuity
end Curvature.Strategy.Provisional
