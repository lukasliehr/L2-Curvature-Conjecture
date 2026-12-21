import Curvature.Registration.Crossing.Closure

/-!
# Time orientation and the two-sided causal bound at a physical cap

In steps 3 and 4 of `sc:registration:crossing-cap`, apply the causal
bound to either orientation. A positive tilt suffices to orient a
local isometry, by pulling the reference normal back to the physical
tangent space and testing the physical clock.
-/

open Filter Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {p a : M} {Γ C : ℝ} {D : Set M}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {F : ℝ × N → M} {b T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F b T γ)

include h

theorem ClosedData.speed_abs (hp : ClosedData I g t Y L G N₀ U₁ Q Γ C p)
    (v : TangentSpace I p) (hv : g p v v ≤ 0) :
    ‖mvfderiv I (spatial Y) p v‖ ≤ C * |mvfderiv I t p v| := by
  by_cases hn : v = 0
  · simp [hn]
  rcases lt_or_gt_of_ne (show mvfderiv I t p v ≠ 0 from
    fun he => (h.space.slab.spatial_positive he hn).not_ge hv) with ht|ht
  · have hh : g p (-v) (-v) ≤ 0 := by
      rwa [map_neg (g p),neg_apply,map_neg,neg_neg]
    have hc := hp.speed (-v) ((h.causal_iff p _).mpr
      ⟨neg_ne_zero.mpr hn,hh,by rwa [map_neg,neg_pos]⟩)
    rwa [map_neg,norm_neg,map_neg,← abs_of_neg ht] at hc
  · rw [abs_of_pos ht]
    exact hp.speed v ((h.causal_iff p v).mpr ⟨hn,hv,ht⟩)

namespace Physical

theorem tilt_pos (hr : R1At I g t Y G N₀ U₁ p) : 0 < tilt I g t Y G N₀ p := by
  have hc := hr.future (normal I g t p) ⟨by
    rw [Timelike,h.space.slab.unit]; exact neg_one_lt_zero,h.space.slab.normal_dt_pos p⟩
  obtain ⟨w,hw⟩ := hr.invertible.surjective (N₀ (Y p))
  rw [tilt,pushedNormal,neg_pos,← hw,← hr.metric,h.space.slab.metric.symm,hr.metric,hw]
  exact hc.2

theorem future_of_tilt
    (hm : ∀ v w, g p v w = G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p w))
    (hu : G (Y p) (N₀ (Y p)) (N₀ (Y p)) = -1)
    (ht : 0 < tilt I g t Y G N₀ p)
    (v : TangentSpace I p) (hv : Timelike g v ∧ 0 < mvfderiv I t p v) :
    G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p v) < 0 ∧
    G (Y p) (N₀ (Y p)) (mvfderiv I Y p v) < 0 := by
  have hi := ClosedData.invertible_of_metric h.space.slab.metric.toSmoothMetric
    h.space.slab.dimension hm
  obtain ⟨w,hw⟩ := hi.surjective (N₀ (Y p))
  have hs : Timelike g w := by
    rw [Timelike,hm,hw,hu]
    exact neg_one_lt_zero
  have hw' : 0 < mvfderiv I t p w := by
    rw [h.clock_normal,div_pos_iff_of_pos_right (h.space.slab.lapse_pos p),hm,hw]
    exact ht
  rw [← hw,← hm,← hm]
  exact ⟨hv.1,h.space.slab.timelike_pair_neg hv.1 hv.2 hs hw'⟩

theorem r1_of_tilt (hy : Y p ∈ U₁)
    (hm : ∀ v w, g p v w = G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p w))
    (hu : G (Y p) (N₀ (Y p)) (N₀ (Y p)) = -1)
    (ht : 0 < tilt I g t Y G N₀ p) : R1At I g t Y G N₀ U₁ p :=
  ⟨hy,ClosedData.invertible_of_metric h.space.slab.metric.toSmoothMetric
    h.space.slab.dimension hm,hm,h.future_of_tilt hm hu ht⟩

end Physical
end Curvature.Registration
