import Curvature.ProductSlab.CapData.Norms
import Curvature.ProductSlab.ShortWave.Result
import Curvature.Recovery.AtomData.Signed

/-!
# The short waves of the entries on the closed cuts

For Lemma `st:fd179-1:atoms`. Theorem `st:a25-short-atoms:wave` for the pullback of a scalar
function gives its bound on every closed cut of positive length in the norms of the framed product.
The graph weight `θ ≤ 1` of the cap norm is dropped. The energy, the mixed norm and the source norms
of the function are finite.
-/

open Filter MeasureTheory Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.AtomData

open Angular (Space)
open Connection (Setting)
open LowReference (whole)
open Optical.NormalizedPhase.Interval
open ProductSlab (EntryWave HomForcing Window chartWeight gradLen hessLen leftOf shortWaveConstant)
open ProductSlab.Impulse (ShortChart ShortData shrink windowIn windowLeft)
open Restart.Completed (Graph HomOne sizeTwo sizeZ)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {D : ProductSlab.Data S}
  (hD : SameProduct D.toFramed P) {Φ : FaceFamily I g t}
  (hu : ∀ σ θ q, D.u σ θ q = Φ.u σ (place P D.full q,θ))
  {Λ' Ks ε M' θ N C_S Kb : ℝ} {h : ShortChart D Λ' Ks ε M' θ N} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]
  (Q : ShortData h C_S Kb X)

section Function

variable {f : M → ℝ} (hf : SmoothScalar I f) {y : C(Icc 0 S, Graph (chartWeight θ))}
  {F : HomForcing 0 S} (T : ProductSlab.Entry D.toFramed (f ∘ place P D.full) y F)
  (K : ClosedCut P.J) (hK : K.left < K.right)
include hD hf

/-- The two norms of the source of the pullback over a window. -/
theorem source_norms : D.total (windowOf K hK) 2 (gradLen (D.setting (windowOf K hK))
      ((D.setting (windowOf K hK)).box (D.over (windowOf K hK) (f ∘ place P D.full)))) =
        (P.slab.over K).bulk (single (gradLen C (C.box f))) ∧
    D.mixed (windowOf K hK) 1 2 (gradLen (D.setting (windowOf K hK))
      ((D.setting (windowOf K hK)).box (D.over (windowOf K hK) (f ∘ place P D.full)))) =
        (P.slab.over K).mixed 1 2 (single (gradLen C (C.box f))) := by
  let W : Window S := windowOf K hK
  have hb : SmoothScalar I (C.box f) := Atoms.smooth_box C hf
  have h₁ : D.over W (f ∘ place P D.full) = f ∘ place P W := rfl
  have h₂ : gradLen (D.setting W) ((D.setting W).box (D.over W (f ∘ place P D.full))) =
      gradLen C (C.box f) ∘ place P W := by
    rw [h₁,(hD.window W).box_map hf,(hD.window W).gradLen_map hb]
  exact ⟨(congrArg (D.total W 2) h₂).trans
      (bulk_norm hD W (ProductSlab.gradLen_continuous C hb)),
    (congrArg (D.mixed W 1 2) h₂).trans (mixed_norm hD W 1 2 _)⟩

/-- The bulk norm of the source over the whole product is finite. -/
theorem source_finite {y : C(Icc 0 S, Graph (chartWeight θ))} {F : HomForcing 0 S}
    (h : ShortChart D Λ' Ks ε M' θ N)
    (T : ProductSlab.Entry D.toFramed (f ∘ place P D.full) y F) :
    (P.slab.over (whole P)).bulk (single (gradLen C (C.box f))) < ⊤ := by
  have h₁ := (source_norms hD hf (whole P) P.lt).1
  have h₂ := (T.source_norms (windowOf (whole P) P.lt)).1
  rw [← h₁,← h₂]
  exact ((h.chart.restrict (windowOf (whole P) P.lt).sub).1.homNorm_top _).lt_top

include T in
/-- The cap norm of the left state is at most the leaf norm of the function at the left end. -/
theorem cap_le : ENNReal.ofReal (Q.impulse.cap (windowIn (windowOf K hK) (windowLeft
      (windowOf K hK))) (leftOf (windowOf K hK) y)) ≤ P.slab.entryLeaf f K.start := by
  let W : Window S := windowOf K hK
  have hθ : θ ≤ 1 := h.weight.symm.trans_le (chartWeight θ).2.2
  have h₁ : ENNReal.ofReal (Q.impulse.cap (windowIn W (windowLeft W)) (leftOf W y)) =
      sizeTwo (D.leaf W.a) (leftOf W y) +
        ENNReal.ofReal θ * sizeZ (D.leaf W.a) (Graph.position (leftOf W y)) := Q.cap_eq _ _
  have h₂ : sizeTwo (D.leaf W.a) (leftOf W y) +
        ENNReal.ofReal θ * sizeZ (D.leaf W.a) (Graph.position (leftOf W y)) =
      D.norm W 2 (hessLen (D.setting W) (f ∘ place P W)) (windowLeft W) +
        D.norm W 2 (gradLen (D.setting W) ((D.setting W).T (f ∘ place P W))) (windowLeft W) +
          ENNReal.ofReal θ *
            D.norm W 2 (gradLen (D.setting W) (f ∘ place P W)) (windowLeft W) :=
    T.left_norm W h.chart (windowLeft W)
  obtain ⟨e₁,e₂,e₃⟩ := entry_norms hD W hf (windowLeft W)
  have hs : timeOf P W (windowLeft W) = K.start := rfl
  rw [e₁,e₂,e₃,hs] at h₂
  refine (h₁.trans h₂).trans_le ?_
  exact add_le_add_right (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hθ)) _

variable [MeasurableSpace M] [BorelSpace M] {G : ℝ → HomOne}
  (w : EntryWave Q (f ∘ place P D.full) y F (windowOf K hK) G)
include hu T w

/-- **Theorem** `st:a25-short-atoms:wave` in the norms of the framed product. -/
theorem entry_bound {c : ℝ} (hc : shortWaveConstant Ks Kb Q.C_i Q.M_n ≤ c) :
    P.slab.EntryBound P.long Φ K c
      (Q.signedBudget (windowOf K hK) (leftOf (windowOf K hK) y) G) f := by
  let W : Window S := windowOf K hK
  have h₁ : D.over W (f ∘ place P D.full) = f ∘ place P W := rfl
  have hs := source_norms hD hf K hK
  have hm : D.mixed W 2 7 (gradLen (D.setting W) (D.over W (f ∘ place P D.full))) =
      (P.slab.over K).mixed 2 7 (single (gradLen C f)) := by
    rw [h₁,(hD.window W).gradLen_map hf]
    exact mixed_norm hD W 2 7 _
  have k (B : ℝ≥0∞) (hB : B ∈ ({ENNReal.ofReal √(W.b - W.a) * D.total W 2 (gradLen (D.setting W)
        ((D.setting W).box (D.over W (f ∘ place P D.full)))), D.mixed W 1 2 (gradLen (D.setting W)
          ((D.setting W).box (D.over W (f ∘ place P D.full))))} : Set ℝ≥0∞)) :
      P.slab.entryEnergy P.long Φ K f + (P.slab.over K).mixed 2 7 (single (gradLen C f)) +
          ENNReal.ofReal (Q.signedBudget W (leftOf W y) G) ≤
        ENNReal.ofReal c * (P.slab.entryLeaf f K.start + B) := by
    have h₂ := w.estimate B hB
    rw [hm] at h₂
    exact (add_le_add_left (add_le_add_left (energy_le hD hu K hK hf) _) _).trans (h₂.trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) (add_le_add_left (cap_le hD Q hf T K hK) _)))
  rintro B (rfl | rfl)
  · exact k _ (.inl (congrArg (ENNReal.ofReal √(K.right - K.left) * ·) hs.1.symm))
  · exact k _ (.inr hs.2.symm)

/-- The energy and the mixed norm of the function are finite. -/
theorem entry_finite : P.slab.entryEnergy P.long Φ K f +
    (P.slab.over K).mixed 2 7 (single (gradLen C f)) < ⊤ := by
  let W : Window S := windowOf K hK
  have h₁ : D.over W (f ∘ place P D.full) = f ∘ place P W := rfl
  have hm : D.mixed W 2 7 (gradLen (D.setting W) (D.over W (f ∘ place P D.full))) =
      (P.slab.over K).mixed 2 7 (single (gradLen C f)) := by
    rw [h₁,(hD.window W).gradLen_map hf]
    exact mixed_norm hD W 2 7 _
  have h₂ := w.estimate _ (.inl rfl)
  rw [hm,← (T.source_norms W).1] at h₂
  refine (add_le_add_left (energy_le hD hu K hK hf) _).trans_lt
    ((le_self_add.trans h₂).trans_lt ?_)
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top,ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩)
  exact ((h.chart.restrict W.sub).1.homNorm_top _).lt_top

end Function

end Curvature.Recovery.AtomData
