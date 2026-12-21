import Curvature.Wave.Representatives.Pointwise

/-!
# Smooth pointwise solution of the Euclidean system

Higher time derivatives and pointwise identities in
`st:a3-linear-wave:euclidean`. The chosen representatives agree with the
original physical classes on every slice, including the initial and
terminal faces.
-/

open Filter MeasureTheory Set
open scoped ContDiff

namespace Curvature.Wave

variable {d q : ℕ} [NeZero d] {T lam Λ : ℝ} {S : System d q}

theorem Compatible.smooth_slices {u : ∀ m : ℕ, ℝ → H d q m}
    (hT : 0 < T) (hu : ∀ m, ContDiffOn ℝ ∞ (u m) (Icc 0 T))
    (hc : ∀ t ∈ Icc 0 T, Compatible (fun m => u m t)) :
    ∃ U : Point d → Eucl q, ContDiffOn ℝ ∞ U (slab T) ∧
      ∀ t ∈ Icc 0 T, (fun x => U (t,x)) =ᵐ[volume] physical 0 (u 0 t) :=
  smooth_representative hT hu (fun m t ht => (hc t ht).physical_eq m)

namespace System.Bounded

theorem representatives (h : S.Bounded T lam Λ)
    {u v f : ∀ m : ℕ, ℝ → H d q m}
    (hu : ∀ t ∈ Icc 0 T, Compatible (fun m => u m t))
    (hv : ∀ t ∈ Icc 0 T, Compatible (fun m => v m t))
    (hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Icc 0 T))
    (hfc : ∀ t ∈ Icc 0 T, Compatible (fun m => f m t))
    (hd : ∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (u m) (v m t) (Icc 0 T) t)
    (he : ∀ m t, t ∈ Icc 0 T → h.solves none m t (u (m+1) t) (v m t) (f m t)) :
    (∀ m, ContDiffOn ℝ ∞ (u m) (Icc 0 T)) ∧ (∀ m, ContDiffOn ℝ ∞ (v m) (Icc 0 T)) ∧
    ∃ U F : Point d → Eucl q, ContDiffOn ℝ ∞ U (slab T) ∧ ContDiffOn ℝ ∞ F (slab T) ∧
      (∀ t ∈ Icc 0 T, (fun x => U (t,x)) =ᵐ[volume] physical 0 (u 0 t)) ∧
      (∀ t ∈ Icc 0 T, (fun x => F (t,x)) =ᵐ[volume] physical 0 (f 0 t)) ∧
      S.Solves T (slab T) U F ∧
      ∀ u₀ : Eucl d → Eucl q, Continuous u₀ → u₀ =ᵐ[volume] physical 0 (u 0 0) →
        (fun x => U (0,x)) = u₀ := by
  obtain ⟨hs,hs'⟩ := h.higher_time hu hf hd he
  obtain ⟨U,hU,hr⟩ := Compatible.smooth_slices h.time hs hu
  obtain ⟨F,hF,hfr⟩ := Compatible.smooth_slices h.time hf hfc
  refine ⟨hs,hs',U,F,hU,hF,hr,hfr,h.pointwise hU hF hu hv hr hfr hd (he 0),?_⟩
  intro u₀ hc ha
  have ht := left_mem_Icc.mpr h.time.le
  exact (Continuous.ae_eq_iff_eq volume (slab_slice_continuous hU.continuousOn ht) hc).mp
    ((hr 0 ht).trans ha.symm)

end System.Bounded
end Curvature.Wave
