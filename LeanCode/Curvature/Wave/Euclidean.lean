import Curvature.Wave.Convergence
import Curvature.Wave.LowUniqueness
import Curvature.Wave.Representatives
import Curvature.Wave.EuclideanCone

/-!
# Linear Euclidean evolution at every order

Theorem 18.26 (`st:a3-linear-wave:euclidean`). The order-indexed
components are compatible in the physical space, with the same initial
datum and force throughout. A single time-smooth family satisfies all
the estimates, including the comparison for arbitrary low-regularity
competitors.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ}
open Metric
open LowUniqueness (asH1)

abbrev Tower (d q : ℕ) := ∀ m : ℕ, ℝ → H d q m
abbrev Data (d q : ℕ) := ∀ m : ℕ, H d q m

structure Evolution (h : S.Bounded T lam Λ) (u₀ : Data d q) (f : Tower d q) where
  u : Tower d q
  v : Tower d q
  solution : Point d → Eucl q
  force : Point d → Eucl q
  initial : ∀ m, u m 0 = u₀ m
  smooth : ∀ m, ContDiffOn ℝ ∞ (u m) (Icc 0 T)
  smooth_derivative : ∀ m, ContDiffOn ℝ ∞ (v m) (Icc 0 T)
  compatible : ∀ t ∈ Icc 0 T, Compatible (fun m => u m t)
  compatible_derivative : ∀ t ∈ Icc 0 T, Compatible (fun m => v m t)
  derivative : ∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (u m) (v m t) (Icc 0 T) t
  equation : ∀ m t, t ∈ Icc 0 T → h.solves none m t (u (m+1) t) (v m t) (f m t)
  bound : ∀ s, 1 ≤ s → ∀ t ∈ Icc 0 T, ‖u s t‖ ≤
    SupportBound.energyConstant d s T lam Λ (S.M T s) *
      (‖u₀ s‖ + ∫ r in (0:ℝ)..T, ‖f s r‖)
  joint : ContDiffOn ℝ ∞ solution (slab T)
  source_smooth : ContDiffOn ℝ ∞ force (slab T)
  represents : ∀ t ∈ Icc 0 T, (fun x => solution (t,x)) =ᵐ[volume] physical 0 (u 0 t)
  source : ∀ t ∈ Icc 0 T, (fun x => force (t,x)) =ᵐ[volume] physical 0 (f 0 t)
  pointwise : S.Solves T (slab T) solution force
  initial_value : ∀ a : Eucl d → Eucl q, Continuous a → a =ᵐ[volume] physical 0 (u₀ 0) →
    (fun x => solution (0,x)) = a

variable {u₀ w₀ : Data d q} {f g : Tower d q}

/-- Simultaneous construction of all Sobolev orders and smooth representatives. -/
theorem System.Bounded.euclidean [NeZero d] (h : S.Bounded T lam Λ) (h₀ : Compatible u₀)
    (hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Icc 0 T))
    (hfc : ∀ t ∈ Icc 0 T, Compatible (fun m => f m t)) :
    Nonempty (Evolution h u₀ f) := by
  obtain ⟨u,v,hi,_,_,hu,hv,he,hb⟩ := h.convergence h₀ hf hfc
  obtain ⟨hs,hs',U,F,hU,hF,hru,hrf,hp,hinit⟩ :=
    h.representatives hu hv hf hfc (fun m t ht => (he m t ht).1) (fun m t ht => (he m t ht).2)
  refine ⟨u,v,U,F,hi,hs,hs',hu,hv,fun m t ht => (he m t ht).1,
    fun m t ht => (he m t ht).2,hb,hU,hF,hru,hrf,hp,?_⟩
  rwa [hi 0] at hinit

namespace Evolution

variable {h : S.Bounded T lam Λ} (e : Evolution h u₀ f)

theorem estimate (s : ℕ) (hs : 1 ≤ s) :
    sSup ((fun t => ‖e.u s t‖) '' Icc 0 T) ≤
      SupportBound.energyConstant d s T lam Λ (S.M T s) *
        (‖u₀ s‖ + ∫ r in (0:ℝ)..T, ‖f s r‖) := by
  refine csSup_le ((nonempty_Icc.mpr h.time.le).image _) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact e.bound s hs t ht

theorem unique {w : ℝ → H d q 1} {w' : ℝ → L d q}
    (hw : ContinuousOn w (Icc 0 T)) (hw' : ContinuousOn w' (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => value (w r)) (w' t) (Icc 0 T) t)
    (he : ∀ t ∈ Icc 0 T, multiply (h.timeCoeff 1 t) (w' t) +
      (∑ j, multiply (h.spaceCoeff j 1 t) (weakD j (w t))) +
        multiply (h.lowerCoeff 1 t) (value (w t)) = physical 0 (f 0 t))
    (hi : physical 1 (u₀ 1) = value (w 0)) :
    EqOn (fun t => asH1 (e.u 1 t)) w (Icc 0 T) := by
  apply h.low_unique_of_solves (e.smooth 1).continuousOn
    (e.smooth_derivative 0).continuousOn _ (e.equation 0) hw hw' hd he
  · rw [e.initial,hi]
  · intro t ht
    exact (e.derivative 0 t ht).congr_of_mem (fun r hr => e.compatible r hr 0) ht

theorem compare (e' : Evolution h w₀ g) {x₀ : Eucl d} {R : ℝ} (hR : 0 < R)
    (hi : (physical 0 (u₀ 0) : Eucl d → Eucl q) =ᵐ[volume.restrict (ball x₀ R)]
      physical 0 (w₀ 0))
    (hf : ∀ t ∈ Icc 0 T, 0 < R - S.speed T lam * t →
      (physical 0 (f 0 t) : Eucl d → Eucl q) =ᵐ[volume.restrict (ball x₀ (R - S.speed T lam * t))]
        physical 0 (g 0 t)) :
    ∀ t ∈ Icc 0 T, (physical 0 (e.u 0 t) : Eucl d → Eucl q)
      =ᵐ[volume.restrict (ball x₀ (R - S.speed T lam * t))] physical 0 (e'.u 0 t) := by
  have ht₀ := left_mem_Icc.mpr h.time.le
  have hu := e.represents 0 ht₀
  have hv := e'.represents 0 ht₀
  rw [e.initial] at hu
  rw [e'.initial] at hv
  have H := h.cone_ae hR e.source_smooth.continuousOn (Regular.of_smooth h.time e.joint) e.pointwise
    e'.source_smooth.continuousOn (Regular.of_smooth h.time e'.joint) e'.pointwise
    (fun t ht hp => EventuallyEq.trans (ae_restrict_of_ae (e.source t ht))
      ((hf t ht hp).trans (ae_restrict_of_ae (e'.source t ht).symm)))
    (EventuallyEq.trans (ae_restrict_of_ae hu) (hi.trans (ae_restrict_of_ae hv.symm)))
  exact fun t ht => EventuallyEq.trans (ae_restrict_of_ae (e.represents t ht).symm)
    ((H t ht).trans (ae_restrict_of_ae (e'.represents t ht)))

end Evolution
end Curvature.Wave
