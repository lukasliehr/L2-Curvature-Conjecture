import Curvature.Cartan.Remainder.LeafSource
import Curvature.Cartan.Remainder.LevelNorms
import Curvature.Cartan.Remainder.WeakEndpoint
import Curvature.Recovery.Order.Scalar

/-!
# The weak norm of `TE₀` on one leaf

Step 4 of `st:a20-cartan-remainder:window`. On a leaf with the bounds (LB1), (LB2) and a global
chart with comparison two and square integrable metric derivatives, every entry of `TE₀` satisfies
the hypotheses of `st:round5-TE:weak-endpoint`. The derivative norms of the metric are only required
to be finite. The constant depends on `C_low` and on the constant of the divergence form.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Cartan.Remainder

open Connection (Level Mat Setting)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Green (covectorLength)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open Recovery

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-! ### The constants -/

/-- The common size of the arrays `X`, `Y`, `U` divided by `ε`. -/
def arrayFactor (K : ℝ) : ℝ := 6 * K + bracketFactor * (2 * K + 3 * K ^ 2)

/-- The common size of the flux and the source divided by `ε²`. -/
def sourceFactor (K : ℝ) : ℝ :=
  arrayFactor K ^ 2 + 2 * arrayFactor K ^ 3 + arrayFactor K ^ 4

theorem factors_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ arrayFactor K ∧ 0 ≤ sourceFactor K := by
  have hb := bracketFactor_nonneg
  have ha : 0 ≤ arrayFactor K := by
    unfold arrayFactor
    positivity
  exact ⟨ha,by unfold sourceFactor; positivity⟩

/-- The constant of the weak norm of `TE₀`. Here `c` is the constant of the divergence form. -/
def weakFactor (K c : ℝ) : ℝ := 48 * (48 * (endpointFactor K * (2 * (c * sourceFactor K))))

theorem endpointFactor_nonneg (K : ℝ) : 0 ≤ endpointFactor K := by
  unfold endpointFactor
  positivity

theorem weakFactor_nonneg {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) : 0 ≤ weakFactor K c := by
  have h₁ := (factors_nonneg hK).2
  have h₂ := endpointFactor_nonneg K
  unfold weakFactor
  positivity

/-- The length of an array is at most the sum of its entries. -/
theorem length_le_entries {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    ‖arrayNorm v‖₊ ≤ ∑ b, ‖v b‖₊ := by
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnnorm,Real.norm_of_nonneg (arrayNorm_nonneg _),NNReal.coe_sum]
  refine (sq_le_sq₀ (arrayNorm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp ?_
  rw [DivCurl.arrayNorm_sq]
  refine le_trans (Finset.sum_le_sum fun b _ => (sq_abs (v b)).ge) ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

section Level

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]

/-- The chart hypothesis on a leaf. There is a global smooth chart onto `ℝ³` with
`I/2 ≤ g ≤ 2I` and `D_x g ∈ L²(dx)`. -/
def FlatChart (b : BilinearField 𝓘(ℝ,X) N) : Prop :=
  ∃ c : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) N X ∞, Comparable (GlobalChart.metric b c) 2 ∧
    ∀ i j k : Fin 3, MemLp (fun y => fderiv ℝ (fun z => GlobalChart.metric b c z (b₃ i) (b₃ j)) y
      (b₃ k)) 2 volume

/-- The gradient bound (LB2) at `p = 3` with zero divergence input. -/
theorem gradient_bound {b : BilinearField 𝓘(ℝ,X) N} {hb : IsRiemannian 𝓘(ℝ,X) b}
    {F : LeafInverse.Frame b} {K : ℝ} (h : ScalarBounds hb F K) : GradientBound hb K := by
  intro v q hq h₆ h₂ f _ hf he
  have h' := h.gradient 3 (3/2) (.inr ⟨rfl,rfl⟩) 0 (.inl rfl) v q hq h₆ h₂ (fun x => -f x) 0 hf.neg
    MemLp.zero ((LeafInverse.leafEquation_scalar F hb 0 q _).mpr fun φ hφ => by
      rw [he φ hφ,← integral_neg]
      exact integral_congr_ae (.of_forall fun x => by ring))
  rwa [eLpNorm_zero,add_zero,show (fun x => -f x) = -f from rfl,eLpNorm_neg] at h'

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {s : ℝ} {j : N → M} (C : Setting I g t) (L : Level I 𝓘(ℝ,X) t s j) {B : Fin 3 → M → Mat}
  (hB : ∀ l u v, SmoothScalar I fun p => B l p u v) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
  (h₁ : ε ≤ 1) (h : LevelSizes C L B (ENNReal.ofReal (K * ε)))
include hB hK hε h₁ h

/-- **Step 3.** The flux is quadratically small in `L^{3/2}` and the source in `L¹`. -/
theorem level_source :
    eLpNorm (fun x => fluxSize C B (j x)) (3/2) (volumeMeasure (C.spatial L)) ≤
      ENNReal.ofReal (sourceFactor K * ε ^ 2) ∧
    eLpNorm (fun x => sourceSize C B (j x)) 1 (volumeMeasure (C.spatial L)) ≤
      ENNReal.ofReal (sourceFactor K * ε ^ 2) := by
  obtain ⟨hD,-⟩ := factors_nonneg hK
  have hb := bracketFactor_nonneg
  have hKε : 0 ≤ K * ε := mul_nonneg hK hε
  let D := arrayFactor K
  let Δ := ENNReal.ofReal (D * ε)
  -- the common size
  have ht : timeSize (ENNReal.ofReal (K * ε)) =
      ENNReal.ofReal (bracketFactor * (2 * (K * ε) + 3 * (K * ε) ^ 2)) := by
    rw [timeSize,ENNReal.ofReal_mul hb,ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
      ENNReal.ofReal_pow hKε,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  have hs : (K * ε) ^ 2 ≤ K ^ 2 * ε := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hε,h₁]) (sq_nonneg K)
  have hl {n : ℕ} [n.AtLeastTwo] (hn : (OfNat.ofNat n : ℝ) ≤ 6) :
      (OfNat.ofNat n : ℝ≥0∞) * ENNReal.ofReal (K * ε) ≤ Δ := by
    rw [← ENNReal.ofReal_ofNat n,← ENNReal.ofReal_mul (Nat.ofNat_nonneg n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₂ := mul_le_mul_of_nonneg_right hn hKε
    have h₃ : 0 ≤ bracketFactor * (2 * K + 3 * K ^ 2) * ε := by positivity
    change _ ≤ arrayFactor K * ε
    unfold arrayFactor
    linarith only [h₂,h₃]
  have h1 : ENNReal.ofReal (K * ε) ≤ Δ := by
    refine le_trans ?_ (hl (n := 4) (by norm_num))
    exact le_mul_of_one_le_left' (by norm_num)
  obtain ⟨x₃,x₆,y₆,u₂⟩ := h.arrays L hB
  have u₂' : eLpNorm (fun x => lowU C B (j x)) 2 (volumeMeasure (C.spatial L)) ≤ Δ := by
    refine u₂.trans ?_
    rw [ht,← ENNReal.ofReal_ofNat 6,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change _ ≤ arrayFactor K * ε
    unfold arrayFactor
    nlinarith only [mul_le_mul_of_nonneg_left hs hb]
  -- measurability
  have hj := L.smooth.continuous
  have hbB : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have he := curlError_smooth C hB
  obtain ⟨sA,s₀,sF,sR,sa,-⟩ := fields_smooth C
  have mA := level_measurable hj sA
  have m₀ := level_measurable hj (s₀.grad (C := C))
  have mX : Measurable fun x => lowX C B (j x) :=
    ((mA.add (level_measurable hj (hbB.grad (C := C)))).add
      (level_measurable hj (secondField_smooth C))).add (level_measurable hj sa)
  have mY : Measurable fun x => lowY C B (j x) :=
    (mX.add (level_measurable hj sF)).add (level_measurable hj (hbB.time (C := C)))
  have mU : Measurable fun x => lowU C B (j x) :=
    (((((level_measurable hj sR).add (level_measurable hj (sA.grad (C := C)))).add
      (level_measurable hj (sA.time (C := C)))).add (level_measurable hj (hbB.jet (C := C) 2))).add
        (level_measurable hj ((hbB.time (C := C)).grad (C := C)))).add
          (level_measurable hj (he.time (C := C))) |>.add (level_measurable hj (he.grad (C := C)))
  -- the powers
  have hp {k : ℕ} (hk : 2 ≤ k) : Δ ^ k ≤ ENNReal.ofReal (D ^ k * ε ^ 2) := by
    change ENNReal.ofReal (D * ε) ^ k ≤ _
    rw [← ENNReal.ofReal_pow (mul_nonneg hD hε),mul_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hε h₁ hk) (pow_nonneg hD k))
  have hD' : 0 ≤ D := hD
  constructor
  · refine (flux_norm mX mU (x₆.trans (hl (n := 4) (by norm_num))) u₂').trans
      ((hp le_rfl).trans (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
    change D ^ 2 ≤ D ^ 2 + 2 * D ^ 3 + D ^ 4
    nlinarith only [pow_nonneg hD' 3,pow_nonneg hD' 4]
  · refine (source_norm mX mY mU mA m₀ (x₃.trans (hl (n := 4) (by norm_num)))
      (y₆.trans (hl (n := 6) le_rfl)) u₂' (h.A₂.trans h1) (h.dA₀.trans h1)).trans ?_
    refine (add_le_add (add_le_add (add_le_add (hp le_rfl) (hp (by norm_num)))
      (hp (by norm_num))) (hp (by norm_num))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine congrArg _ ?_
    change _ = (D ^ 2 + 2 * D ^ 3 + D ^ 4) * ε ^ 2
    ring

/-- **Step 4.** The weak norm of `TE₀` on the leaf. -/
theorem level_weak {c : ℝ} (hc : 0 ≤ c) (hs : Splits C (fluxSize C B) (sourceSize C B) c
      (lapField C (time C (curlError C B)))) (hI : GradientBound (C.spatial L) K)
    (hf : FlatChart (inducedField 𝓘(ℝ,X) I j g)) :
    Lorentz.weak (volumeMeasure (C.spatial L))
        (fun x => arrayNorm (time C (curlError C B) (j x))) 3 ≤
      ENNReal.ofReal (weakFactor K c * ε ^ 2) := by
  obtain ⟨c₀,hc₀,hD⟩ := hf
  haveI : T2Space N := GlobalChart.hausdorff c₀
  obtain ⟨n₁,n₂⟩ := level_source C L hB hK hε h₁ h
  have hw : SmoothArray I (time C (curlError C B)) := (curlError_smooth C hB).time
  have hS := (factors_nonneg hK).2
  have hE := endpointFactor_nonneg K
  let R := ENNReal.ofReal (c * (sourceFactor K * ε ^ 2))
  have hR : ENNReal.ofReal c * ENNReal.ofReal (sourceFactor K * ε ^ 2) = R :=
    (ENNReal.ofReal_mul hc).symm
  have w₂ : levelSize C L 2 (time C (curlError C B)) < ⊤ := by
    refine (h.time_error L hB).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)⟩)
  have hb (b : Fin 3 × Fin 4 × Fin 4) : Lorentz.weak (volumeMeasure (C.spatial L))
      (fun x => time C (curlError C B) (j x) b) 3 ≤
        ENNReal.ofReal (endpointFactor K) * (R + R) := by
    obtain ⟨q,f,hq,hf,he,hqm,hfm⟩ := leaf_equation C L hw hs b
    have q₁ : eLpNorm (covectorLength (inducedField 𝓘(ℝ,X) I j g) q) (3/2)
        (volumeMeasure (C.spatial L)) ≤ R := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _).trans
        ((mul_le_mul_right n₁ _).trans_eq hR)
      rw [Real.norm_of_nonneg (LeafInverse.Frame.length_nonneg q x)]
      exact (hqm x).trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hc)
    have f₁ : eLpNorm f 1 (volumeMeasure (C.spatial L)) ≤ R := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _).trans
        ((mul_le_mul_right n₂ _).trans_eq hR)
      exact (hfm x).trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hc)
    refine (weak_endpoint c₀ hc₀ hD hI (leaf_entry_smooth L hw b) hq hf he
      (memLp_entry C L hw b w₂)
      ⟨(hq.length_continuous (C.spatial L)).aestronglyMeasurable,q₁.trans_lt ENNReal.ofReal_lt_top⟩
      ⟨hf.continuous.aestronglyMeasurable,f₁.trans_lt ENNReal.ofReal_lt_top⟩).trans ?_
    exact mul_le_mul_right (add_le_add q₁ f₁) _
  have hv := weak_le_sum (μ := volumeMeasure (C.spatial L))
    (v := fun x => arrayNorm (time C (curlError C B) (j x)))
    (u := fun (b : Fin 3 × Fin 4 × Fin 4) x => time C (curlError C B) (j x) b)
    (.of_forall fun x => length_le_entries _)
  refine hv.trans ?_
  have hn : Fintype.card (Fin 3 × Fin 4 × Fin 4) = 48 := by simp
  refine (mul_le_mul_right ((Finset.sum_le_sum fun b _ => hb b).trans_eq
    (Finset.sum_const _)) _).trans_eq ?_
  rw [Finset.card_univ,hn,nsmul_eq_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hE,← ENNReal.ofReal_natCast 48,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine congrArg _ ?_
  unfold weakFactor
  push_cast
  ring

end Level

end Curvature.Cartan.Remainder
