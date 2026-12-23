import Curvature.LowReference.Normalized

/-!
# Paths over a finite closed cover

For Lemma `st:fd180-8:global`. On each member of a finite closed cover the norm jets of a smooth
field represent its classical time derivatives. They agree on the overlaps since a class with the
given representative is unique. At a time t the members which miss t do not matter, and the
derivatives within the remaining ones combine to the derivative within the union, also at the caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.LowReference

open Bel (ChartPoint ChartSmooth)
open Connection.Buffer (Cb H Path path_iff)
open Coulomb.Window (BoundedPath SobolevPath)
open Harmonic (X)

section Union

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {N : ℕ}

/-- A derivative within each member of a finite closed family that contains the point is a
derivative within the union. -/
theorem union_derivative {I : Fin N → Set ℝ} (hc : ∀ j, IsClosed (I j)) {y : ℝ → Y} {y' : Y}
    {t : ℝ} (h : ∀ j, t ∈ I j → HasDerivWithinAt y y' (I j) t) :
    HasDerivWithinAt y y' (⋃ j, I j) t := by
  have hj (j : Fin N) : HasDerivWithinAt y y' (I j) t := by
    by_cases ht : t ∈ I j
    · exact h j ht
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [(hc j).closure_eq])
  have hs (s : Finset (Fin N)) : HasDerivWithinAt y y' (⋃ j ∈ s, I j) t := by
    induction s using Finset.induction_on with
    | empty => exact HasFDerivWithinAt.of_notMem_closure (by simp)
    | insert j s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hj j).union ih
  simpa using hs Finset.univ

/-- A finite cover of `[s,e]` by closed intervals of positive length. -/
structure Cover (s e : ℝ) (a b : Fin N → ℝ) : Prop where
  pos : s < e
  lt : ∀ j, a j < b j
  cover : ⋃ j, Icc (a j) (b j) = Icc s e

variable {s e : ℝ} {a b : Fin N → ℝ}

theorem Cover.subset (h : Cover s e a b) (j : Fin N) : Icc (a j) (b j) ⊆ Icc s e :=
  h.cover ▸ subset_iUnion (fun j => Icc (a j) (b j)) j

theorem Cover.exists_mem (h : Cover s e a b) {t : ℝ} (ht : t ∈ Icc s e) :
    ∃ j, t ∈ Icc (a j) (b j) := by
  rw [← h.cover] at ht
  exact mem_iUnion.mp ht

/-- Smooth paths over the members whose jets represent the same successive derivatives combine to a
smooth path over the whole interval. -/
theorem Cover.glue (h : Cover s e a b) {R : ℕ → ℝ → Y → Prop}
    (hu : ∀ k t y y', R k t y → R k t y' → y = y')
    (hF : ∀ j, ∃ F : ℝ → Y, Path (a j) (b j) ⊤ F ∧ ∀ k, ∀ t ∈ Icc (a j) (b j),
      R k t (iteratedDerivWithin k F (Icc (a j) (b j)) t)) :
    ∃ F : ℝ → Y, Path s e ⊤ F ∧ ∀ t ∈ Icc s e, R 0 t (F t) := by
  classical
  choose F hF hR using hF
  have he (k : ℕ) (t : ℝ) (ht : t ∈ Icc s e) : ∃ y, R k t y := by
    obtain ⟨j, hj⟩ := h.exists_mem ht
    exact ⟨_, hR j k t hj⟩
  let U (k : ℕ) (t : ℝ) : Y := if ht : t ∈ Icc s e then (he k t ht).choose else 0
  have hU (k : ℕ) {t : ℝ} (ht : t ∈ Icc s e) : R k t (U k t) := by
    simp only [U, dif_pos ht]
    exact (he k t ht).choose_spec
  have hd (k : ℕ) {t : ℝ} (_ : t ∈ Icc s e) :
      HasDerivWithinAt (U k) (U (k+1) t) (Icc s e) t := by
    rw [← h.cover]
    refine union_derivative (fun _ => isClosed_Icc) fun j hj => ?_
    have hi (k : ℕ) : EqOn (U k) (iteratedDerivWithin k (F j) (Icc (a j) (b j)))
        (Icc (a j) (b j)) := fun r hr => hu k r _ _ (hU k (h.subset j hr)) (hR j k r hr)
    have hs : ContDiffOn ℝ (∞ : ℕ∞ω) (F j) (Icc (a j) (b j)) := (path_smooth (h.lt j)).mp (hF j)
    have hw := (hs.differentiableOn_iteratedDerivWithin (m := k)
      (by exact_mod_cast ENat.coe_lt_top k) (uniqueDiffOn_Icc (h.lt j)) t hj).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ, ← hi (k+1) hj] at hw
    exact hw.congr (hi k) (hi k hj)
  exact ⟨U 0, (path_iff h.pos).mpr ⟨U, fun _ _ => rfl, fun k _ _ ht =>
    (hd k ht).continuousWithinAt, fun k _ _ ht => hd k ht⟩, fun _ ht => hU 0 ht⟩

end Union

section Classical

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ChartPoint → V}
  {s e a b : ℝ}

/-- Time derivatives within a shorter interval. -/
theorem iterate_restrict (he : s < e) (hab : a < b) (hs : Icc a b ⊆ Icc s e)
    (hf : ChartSmooth (window s e) f) (k : ℕ) :
    EqOn ((timeDerivative a b)^[k] f) ((timeDerivative s e)^[k] f) (window a b) := by
  induction k generalizing f with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    have h₁ : EqOn (timeDerivative a b f) (timeDerivative s e f) (window a b) := fun z hz =>
      ((time_derivative he hf (hs hz.1) z.2).mono hs).derivWithin (uniqueDiffOn_Icc hab z.1 hz.1)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (iterate_congr h₁ k).trans (ih (smooth_time he hf))

end Classical

section Classes

variable {N : ℕ} {s e : ℝ} {a b : Fin N → ℝ} (h : Cover s e a b)
include h

/-- The class of bounded paths over the members gives the one over the whole interval. -/
theorem ClassC.glue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ChartPoint → V}
    (hf : ChartSmooth (window s e) f) (hc : ∀ j, ClassC (a j) (b j) f) : ClassC s e f where
  smooth := hf
  path m := h.glue (R := fun k t (u : Cb m V) =>
      Cb.field u = fun x => ((timeDerivative s e)^[k] f) (t,x))
    (fun _ _ _ _ h₁ h₂ => Cb.ext (h₁.trans h₂.symm)) fun j => by
      obtain ⟨F, hF, he⟩ := (hc j).path m
      exact ⟨F, hF, fun k t ht => (bounded_jet (h.lt j) (hc j).smooth hF he k ht).trans
        (slice_congr (iterate_restrict h.pos (h.lt j) (h.subset j) hf k) ht)⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {f : ChartPoint → V}

/-- The class of square integrable paths over the members gives the one over the whole interval. -/
theorem ClassH.glue (hf : ChartSmooth (window s e) f) (hc : ∀ j, ClassH (a j) (b j) f) :
    ClassH s e f where
  smooth := hf
  path m := h.glue (R := fun k t (u : H m V) =>
      H.value m u =ᵐ[volume] fun x => ((timeDerivative s e)^[k] f) (t,x))
    (fun _ _ _ _ h₁ h₂ => H.ext (Lp.ext (h₁.trans h₂.symm))) fun j => by
      obtain ⟨F, hF, he⟩ := (hc j).path m
      exact ⟨F, hF, fun k t ht => (square_jet (h.lt j) (hc j).smooth hF he k ht).trans
        (.of_eq (slice_congr (iterate_restrict h.pos (h.lt j) (h.subset j) hf k) ht))⟩

theorem ClassB.glue (hf : ChartSmooth (window s e) f) (hc : ∀ j, ClassB (a j) (b j) f) :
    ClassB s e f where
  bounded := ClassC.glue h hf fun j => (hc j).bounded
  gradient := ClassH.glue h (smooth_gradient h.pos hf) fun j => (hc j).gradient

end Classes

/-! ### Reciprocals and substitution -/

section Reciprocal

variable {s b : ℝ} {U W E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The formula `D_p v = -v (D_p u) v` for the reciprocal v of u, for a bilinear product. -/
theorem ClassB.reciprocal (P : U →L[ℝ] W →L[ℝ] E) (Q : W →L[ℝ] E →L[ℝ] W)
    {u : ChartPoint → U} {v : ChartPoint → W} {c : E} (hu : ClassB s b u) (hv : ClassC s b v)
    (h₁ : ∀ z ∈ window s b, P (u z) (v z) = c)
    (h₂ : ∀ z ∈ window s b, ∀ w, Q (v z) (P (u z) w) = w) : ClassB s b v := by
  refine ClassB.of_partials hv fun p => ?_
  have hH : ClassH s b fun z => -Q (v z) (P.flip (v z) (spacePartial p u z)) :=
    (ClassH.apply₂ Q hv (ClassH.apply₂ P.flip hv (hu.partialH p))).linear
      (-ContinuousLinearMap.id ℝ W)
  refine hH.congr fun z hz => ?_
  have hd₁ := (slice_smooth hu.bounded.smooth hz.1).differentiable (by simp) z.2
  have hd₂ := (slice_smooth hv.smooth hz.1).differentiable (by simp) z.2
  have hp := P.hasFDerivAt_of_bilinear hd₁.hasFDerivAt hd₂.hasFDerivAt
  have hc : (fun x : X => P (u (z.1,x)) (v (z.1,x))) = fun _ => c :=
    funext fun x => h₁ (z.1,x) ⟨hz.1, mem_univ _⟩
  rw [hc] at hp
  have h₀ := DFunLike.congr_fun (hp.unique (hasFDerivAt_const c z.2)) (Sobolev.axis p)
  have h₃ : P (u z) (spacePartial p v z) + P (spacePartial p u z) (v z) = 0 := h₀
  have h₄ := congrArg (Q (v z)) (eq_neg_of_add_eq_zero_left h₃)
  rw [h₂ z hz, map_neg] at h₄
  exact h₄

end Reciprocal

end Curvature.LowReference
