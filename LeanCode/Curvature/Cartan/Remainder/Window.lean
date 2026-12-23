import Curvature.Cartan.Remainder.LevelWeak
import Curvature.Cartan.Remainder.SourceRows
import Curvature.Cartan.Remainder.Supremum

/-!
# The Cartan remainder from the leaf estimates

Theorem `st:a20-cartan-remainder:window`. On a reference slab with a normalized potential, the
bounds (LB1), (LB2) and a global chart with comparison two and `D_x g ∈ L²(dx)` on each leaf give

`sup ‖TE₀‖_{3,∞} + sup ‖Z‖_{3,∞} ≤ Cε² + C‖dA₀‖_{L^∞L³}`,

where the first supremum is at most `Cε²`. The constant depends only on `C_low`. The derivative
norms in the charts are only required to be finite on each leaf. The bounds (LB3), (LB4) are not
used. The last norm is the essential supremum in time, which is the ordinary supremum by the
continuity of `dA₀` through both caps.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Cartan.Remainder

open Connection (Setting)
open Harmonic (X)
open Recovery (FramedSlab ScalarBounds SmoothArray curlA curlError fields_smooth grad lapField
  spatialFrame temporalField time)
open Temporal (Leaf inclusion)

attribute [local instance] leafCountable

/-! ### The bounds on one leaf -/

section Framed

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  {h : FramedSlab C J P j} {B : Potential I M} {K ε : ℝ}

/-- The bounds (LB1) at one time in the form used on the leaf. -/
theorem level_sizes (hK : 0 ≤ K) (hε : 0 ≤ ε) (h₁ : ε ≤ 1) (F : h.LeafBounds B K ε) (s : J) :
    LevelSizes C (h.level s) B.B (ENNReal.ofReal (K * ε)) := by
  have hc := F.connection s
  have he := F.energy s
  have hd : h.leaves.meet (grad C (curlError C B.B)) [2,3] s ≤ ENNReal.ofReal (K * ε) :=
    (F.error s).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (by nlinarith only [hε,h₁]) hK))
  have c₁ := (le_self_add.trans (le_self_add.trans le_self_add)).trans hc
  have c₂ := (le_add_self.trans (le_self_add.trans le_self_add)).trans hc
  have c₃ := (le_add_self.trans le_self_add).trans hc
  have c₄ := le_add_self.trans hc
  have e₁ := (le_self_add.trans (le_self_add.trans (le_self_add.trans
    (le_self_add.trans (le_self_add.trans le_self_add))))).trans he
  have e₂ := (le_add_self.trans (le_self_add.trans (le_self_add.trans
    (le_self_add.trans (le_self_add.trans le_self_add))))).trans he
  have e₃ := (le_add_self.trans (le_self_add.trans
    (le_self_add.trans (le_self_add.trans le_self_add)))).trans he
  have e₄ := (le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans he
  have e₅ := (le_add_self.trans (le_self_add.trans le_self_add)).trans he
  have e₆ := (le_add_self.trans le_self_add).trans he
  have e₇ := le_add_self.trans he
  exact {
    A₂ := (h.leaves.slice_le_meet (by simp) s).trans c₁
    A₆ := (h.leaves.slice_le_meet (by simp) s).trans c₁
    full := (h.leaves.slice_le_meet (by simp) s).trans c₂
    a₃ := (h.leaves.slice_le_meet (by simp) s).trans c₃
    a₆ := (h.leaves.slice_le_meet (by simp) s).trans c₃
    k₃ := (h.leaves.slice_le_meet (by simp) s).trans c₄
    k₆ := (h.leaves.slice_le_meet (by simp) s).trans c₄
    curvature := e₁
    dA := e₂
    TA := e₃
    ddB := e₄
    dTB := e₅
    dB₂ := (h.leaves.slice_le_meet (by simp) s).trans e₆
    dB₆ := (h.leaves.slice_le_meet (by simp) s).trans e₆
    TB := e₇
    dE := (h.leaves.slice_le_meet (by simp) s).trans hd
    dA₀ := F.temporal s }

/-- The weak norm of `TE₀` on every leaf of a framed slab. -/
theorem framed_weak {c : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (h₁ : ε ≤ 1) (hc : 0 ≤ c)
    (hs : Splits C (fluxSize C B.B) (sourceSize C B.B) c (lapField C (time C (curlError C B.B))))
    (F : h.LeafBounds B K ε)
    (G : ∀ s, ScalarBounds (C.spatial (h.level s)) (spatialFrame C (h.level s)) K)
    (hf : ∀ s, FlatChart (inducedField 𝓘(ℝ,X) I (j s) g)) (s : J) :
    weakSlice h.leaves (time C (curlError C B.B)) s ≤ ENNReal.ofReal (weakFactor K c * ε ^ 2) :=
  level_weak C (h.level s) B.smooth hK hε h₁ (level_sizes hK hε h₁ F s) hc hs
    (gradient_bound (G s)) (hf s)

end Framed

/-! ### The theorem -/

/-- The constant of the theorem. -/
def windowFactor (K c : ℝ) : ℝ := weakFactor K c + 16 * (weakFactor K c + K + K ^ 2) + 16

/-- **Theorem** `st:a20-cartan-remainder:window`. The Cartan remainder from the leaf estimates.
The constant is chosen after `C_low = K` and before the slab, its potential and `ε`. -/
theorem cartan_window (K : ℝ) (hK : 1 ≤ K) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      {C : Setting I g t} [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
      [Nonempty M] {J : Time.Domain} {a : J} {b : ℝ} [∀ s : J, ChartedSpace X (Leaf J t s)]
      [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] {Φ : ℝ × Leaf J t a → M}
      (h : ReferenceSlab C J a b Φ) (B : Potential I M) {ε : ℝ}, 0 < ε → ε ≤ 1 →
      h.framed.Normalized B → h.framed.LeafBounds B K ε →
      (∀ s, ScalarBounds (C.spatial (h.level s)) (spatialFrame C (h.level s)) K) →
      (∀ s, FlatChart (inducedField 𝓘(ℝ,X) I (inclusion J t s) g)) →
      (⨆ s, weakSlice h.framed.leaves (time C (curlError C B.B)) s) ≤
        ENNReal.ofReal (c * ε ^ 2) ∧
      (⨆ s, weakSlice h.framed.leaves (time C (curlError C B.B)) s) +
          ⨆ s, weakSlice h.framed.leaves (remainderArray B C) s ≤
        ENNReal.ofReal (c * ε ^ 2) +
          ENNReal.ofReal c * h.framed.leaves.mixed ⊤ 3 (grad C (temporalField C)) := by
  obtain ⟨c₀,hc₀,hS⟩ := source_splits.{u₁,u₂,u₃}
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hw := weakFactor_nonneg hK₀ hc₀
  have hc : 0 ≤ windowFactor K c₀ := by
    unfold windowFactor
    positivity
  apply Exists.intro (windowFactor K c₀)
  refine ⟨hc,?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C _ _ _ _ J a b _ _ Φ h B ε hε h₁ hn F G hf
  haveI (s : J) : T2Space (Leaf J t s) := GlobalChart.hausdorff (hf s).choose
  -- the potential equation at every point of the slab
  have he (l : Fin 3) (u v : Fin 4) (p : M) :
      C.lap (fun q => B.B l q u v) p = -curlA C l p u v := by
    have hp := (FramedSlab.normalized_iff.mp hn l u v ⟨t p,h.product.values p⟩).2.2 ⟨p,rfl⟩
    exact neg_eq_iff_eq_neg.mp hp
  have hs := hS C h.vacuum h.coulomb B.smooth he
  have hW (s : J) := framed_weak hK₀ hε.le h₁ hc₀ hs F G hf s
  have hε₂ : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hsup : ⨆ s, weakSlice h.framed.leaves (time C (curlError C B.B)) s ≤
      ENNReal.ofReal (weakFactor K c₀ * ε ^ 2) := iSup_le hW
  refine ⟨hsup.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hε₂)),?_⟩
  · unfold windowFactor
    nlinarith only [hw,hK₀,sq_nonneg K]
  -- the remainder
  let S := h.framed.leaves.mixed ⊤ 3 (grad C (temporalField C))
  have hS₀ (s : J) : h.framed.leaves.slice 3 (grad C (temporalField C)) s ≤ S := by
    have hu : Continuous (grad C (temporalField C)) :=
      ((fields_smooth C).2.1.grad (C := C)).continuous
    refine (h.framed.leaves.slice_le_sup 3 _ s).trans_eq ?_
    exact (ordinary_sup h hu 3).symm
  have hZ (s : J) : weakSlice h.framed.leaves (remainderArray B C) s ≤
      ENNReal.ofReal (16 * (weakFactor K c₀ + K + K ^ 2) * ε ^ 2) + 16 * S := by
    have hl := level_sizes hK₀ hε.le h₁ F s
    have hE : h.framed.leaves.slice 3 (grad C (curlError C B.B)) s ≤
        ENNReal.ofReal (K * ε ^ 2) :=
      (h.framed.leaves.slice_le_meet (by simp) s).trans (F.error s)
    have hA : h.framed.leaves.slice 6 (Recovery.connectionField C) s ^ 2 ≤
        ENNReal.ofReal (K ^ 2 * ε ^ 2) := by
      refine (pow_le_pow_left' hl.full 2).trans_eq ?_
      rw [← ENNReal.ofReal_pow (by positivity),mul_pow]
    refine (framed_slices h.framed B s).2.trans ((mul_le_mul_right (add_le_add (add_le_add
      (add_le_add (hW s) hE) (hS₀ s)) hA) _).trans_eq ?_)
    rw [add_right_comm,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),mul_add,← ENNReal.ofReal_ofNat 16,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    ring
  refine (add_le_add hsup (iSup_le hZ)).trans ?_
  rw [← add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul_left ?_ _)
  · unfold windowFactor
    nlinarith only [hε₂]
  · rw [← ENNReal.ofReal_ofNat 16]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold windowFactor
    nlinarith only [hw,hK₀,sq_nonneg K]

end Curvature.Cartan.Remainder
