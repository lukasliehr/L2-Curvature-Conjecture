import Curvature.Wave.SmoothEvolution.Joint

/-!
# Smooth representative of an evolution in every Sobolev order

`st:fm020-2:smooth-evolution`. Bootstrap time regularity simultaneously
in every order. The continuous representatives from different orders
agree everywhere in each spatial slice since the physical classes agree.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d q : ℕ} {T : ℝ}

/-- Spatial derivative with natural-number indexing on both sides. -/
def spatialPartial (m : ℕ) (j : Fin d) {q : ℕ} :
    H d q ↑(m+1 : ℕ) →L[ℝ] H d q m :=
  (spatialD m j).comp (lower (by simp : (m : ℝ)+1 ≤ ↑(m+1 : ℕ)))

theorem spatialPartial_bound (m : ℕ) (j : Fin d) (u : H d q ↑(m+1 : ℕ)) :
    ‖spatialPartial m j u‖ ≤ ‖u‖ := by
  rw [spatialPartial, ContinuousLinearMap.comp_apply]
  exact (spatialD_bound _ _).trans (lower_bound _ u)

theorem spatialPartial_weak (m : ℕ) (j : Fin d) (u : H d q ↑(m+1 : ℕ)) :
    HasWeakDeriv volume ⊤ [axis j] (physical (m+1) u) (physical m (spatialPartial m j u)) := by
  have h := spatialD_weak (Nat.cast_nonneg m) j (lower (by simp : (m : ℝ)+1 ≤ ↑(m+1 : ℕ)) u)
  rw [physical_lower] at h
  exact h

/-- Smooth operator coefficients at each order. The source and operators
may depend on the order in this regularity argument. -/
def Evolves (T : ℝ) (u : ∀ m : ℕ, ℝ → H d q m) : Prop :=
  ∀ m : ℕ, ∃ (f : ℝ → H d q m) (A : Fin d → ℝ → H d q m →L[ℝ] H d q m)
      (B : ℝ → H d q m →L[ℝ] H d q m),
    ContDiffOn ℝ ∞ f (Icc 0 T) ∧ (∀ j, ContDiffOn ℝ ∞ (A j) (Icc 0 T)) ∧
    ContDiffOn ℝ ∞ B (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (u m)
      (f t + (∑ j, A j t (spatialPartial m j (u (m+1) t))) + B t (u m t)) (Icc 0 T) t

variable {u : ∀ m : ℕ, ℝ → H d q m} {U : ℝ → L d q}

theorem Evolves.smooth (h : Evolves T u) (hT : 0 < T) (m : ℕ) :
    ContDiffOn ℝ ∞ (u m) (Icc 0 T) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing m with
  | zero =>
    obtain ⟨_,_,_,_,_,_,hd⟩ := h m
    exact contDiffOn_zero.mpr fun t ht => (hd t ht).continuousWithinAt
  | succ k ih =>
    obtain ⟨f,A,B,hf,hA,hB,hd⟩ := h m
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hT)]
    refine ⟨fun t ht => (hd t ht).differentiableWithinAt, by simp, ?_⟩
    have hc : ContDiffOn ℝ k (fun t => ∑ j, A j t (spatialPartial m j (u (m+1) t))) (Icc 0 T) :=
      ContDiffOn.sum fun j _ => (contDiffOn_infty.mp (hA j) k).clm_apply
        ((spatialPartial m j).contDiff.comp_contDiffOn (ih (m+1)))
    exact (((contDiffOn_infty.mp hf k).add hc).add
      ((contDiffOn_infty.mp hB k).clm_apply (ih m))).congr fun t ht =>
        (hd t ht).derivWithin (uniqueDiffOn_Icc hT _ ht)

variable [NeZero d]

/-- Jointly smooth representatives from time-smooth compatible Sobolev curves. -/
theorem smooth_representative (hT : 0 < T)
    (hu : ∀ m : ℕ, ContDiffOn ℝ ∞ (u m) (Icc 0 T))
    (hc : ∀ m : ℕ, ∀ t ∈ Icc 0 T, physical m (u m t) = U t) :
    ∃ F : Point d → Eucl q, ContDiffOn ℝ ∞ F (slab T) ∧
      ∀ t ∈ Icc 0 T, (fun x => F (t,x)) =ᵐ[volume] U t := by
  let F (p : Point d) := Hs.realRepresentative (u (d+1) p.1) p.2
  have h₀ : (d : ℝ)/2 < ↑(d+1 : ℕ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) d)]
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : (fun x => F (t,x)) =ᵐ[volume] U t := by
    rw [← hc (d+1) t ht]
    exact Hs.realRepresentative_ae h₀ (u (d+1) t) (Nat.cast_nonneg _)
  refine ⟨F, contDiffOn_infty.mpr fun k => ?_,he⟩
  let m := k+d+1
  have hm : (k : ℝ) + d/2 < (m : ℝ) := by
    unfold m
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) d)]
  refine (representative_joint hT k hm (hu m)).congr ?_
  rintro ⟨t,x⟩ ht
  have hh : (d : ℝ)/2 < (m : ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have ha : (fun y => F (t,y)) =ᵐ[volume] physical m (u m t) := by
    rw [hc m t ht]
    exact he t ht
  exact congrFun (Hs.realRepresentative_unique (hs₀ := Nat.cast_nonneg m) hh (u m t)
    (Hs.realRepresentative_continuous h₀ (u (d+1) t)) ha) x

theorem smooth_evolution (hT : 0 < T) (h : Evolves T u)
    (hc : ∀ m : ℕ, ∀ t ∈ Icc 0 T, physical m (u m t) = U t) :
    (∀ m : ℕ, ContDiffOn ℝ ∞ (u m) (Icc 0 T)) ∧
    ∃ F : Point d → Eucl q, ContDiffOn ℝ ∞ F (slab T) ∧
      ∀ t ∈ Icc 0 T, (fun x => F (t,x)) =ᵐ[volume] U t :=
  ⟨h.smooth hT, smooth_representative hT (h.smooth hT) hc⟩

end Curvature.Wave
