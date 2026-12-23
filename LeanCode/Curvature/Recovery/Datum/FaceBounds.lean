import Curvature.Recovery.Datum.Slices
import Curvature.Recovery.Datum.Trace
import Curvature.Recovery.Order.JetProducts

/-!
# Norms on the faces of a datum

Lemma `st:fd178-1:trace` for arrays, with one constant for all the faces of all data. Bounds of an
array in `L^∞_t L⁶` and of its gradient in `L^∞_t L²` give a bound in `L⁴(H)`. The array
`(A, A₀, TB, dB)` collects the factors which occur in the time commutators.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

open DivCurl (arrayNorm arrayNorm_nonneg)
open Harmonic (X)
open Optical.FixedFace (Dominated)

/-- The labels `(σ,ω,v)` of the faces `{u_σ(·,ω) = v}`. -/
abbrev FaceLabel : Type := Strategy.Sign × Angular.Sphere × ℝ

/-- The norm of the jets of two arrays which are written as one. -/
theorem joined_norm {E H M Y ι ι' β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Connection.Setting I g t) [MeasurableSpace Y]
    {μ : Measure Y} {j : Y → M} [Fintype ι] [Fintype ι'] [Fintype β] (W : β → List (Fin 4))
    {U : M → ι → ℝ} {V : M → ι' → ℝ} {p : ℝ≥0∞}
    (hU : AEStronglyMeasurable (fun y => arrayNorm (words C W U (j y))) μ)
    (hV : AEStronglyMeasurable (fun y => arrayNorm (words C W V (j y))) μ) (hp : 1 ≤ p) :
    eLpNorm (fun y => arrayNorm (words C W (joined U V) (j y))) p μ ≤
      eLpNorm (fun y => arrayNorm (words C W U (j y))) p μ +
        eLpNorm (fun y => arrayNorm (words C W V (j y))) p μ := by
  refine le_trans (eLpNorm_mono_real (g := fun y => arrayNorm (words C W U (j y)) +
    arrayNorm (words C W V (j y))) fun y => ?_) (eLpNorm_add_le hU hV hp)
  rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
  exact (words_joined C W U V (j y)).1

namespace ForcingModel

variable {κ : ForcingConstants} {m : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-! ### One face -/

section Single

variable (x : ForcingModel.{u₁,u₂,u₃} κ m) (y : FaceLabel)

/-- The measure `n dt dA_t` of the face with the label `y` over the cut. -/
def face : Measure x.M := x.P.slab.faceMeasure x.P.long x.Φ x.K y

/-- `‖U‖_{L^p(H)}` -/
def faceNorm (p : ℝ≥0∞) (U : x.M → ι → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun q => arrayNorm (U q)) p (x.face y)

variable {p : ℝ≥0∞} {U : x.M → ι → ℝ} {V : x.M → ι' → ℝ}

theorem faceNorm_le {c : ℝ} (h : ∀ q, arrayNorm (U q) ≤ c * arrayNorm (V q)) :
    x.faceNorm y p U ≤ ENNReal.ofReal c * x.faceNorm y p V :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun q => by
    rw [Real.norm_of_nonneg (arrayNorm_nonneg _),Real.norm_of_nonneg (arrayNorm_nonneg _)]
    exact h q) p

theorem faceNorm_mono (h : ∀ q, arrayNorm (U q) ≤ arrayNorm (V q)) :
    x.faceNorm y p U ≤ x.faceNorm y p V :=
  eLpNorm_mono_real fun q => (Real.norm_of_nonneg (arrayNorm_nonneg _)).trans_le (h q)

theorem face_measurable (hU : SmoothArray x.I U) :
    AEStronglyMeasurable (fun q => arrayNorm (U q)) (x.face y) :=
  (measurable_length hU.continuous.measurable).aestronglyMeasurable

theorem faceNorm_le_entries (hU : SmoothArray x.I U) (hp : 1 ≤ p) :
    x.faceNorm y p U ≤ ∑ b, eLpNorm (fun q => U q b) p (x.face y) := by
  have he : (fun q => ∑ b, |U q b|) = ∑ b, fun q => |U q b| :=
    funext fun q => (Finset.sum_apply q Finset.univ fun b q => |U q b|).symm
  refine (eLpNorm_mono_real (g := fun q => ∑ b, |U q b|) fun q => ?_).trans ?_
  · rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
    exact Strategy.norm_le_sum _
  rw [he]
  have hc (b : ι) : Continuous fun q => U q b := (continuous_apply b).comp hU.continuous
  exact (eLpNorm_sum_le (fun b _ => (hc b).abs.aestronglyMeasurable) hp).trans
    (Finset.sum_le_sum fun b _ => (eLpNorm_norm (fun q => U q b)).le)

private theorem root_bound {e c a : ℝ≥0∞} (hc : 1 ≤ c) (h : e ^ 4 ≤ c * a ^ 3 * a) : e ≤ c * a := by
  refine (ENNReal.pow_le_pow_left_iff (n := 4) (by norm_num)).mp (h.trans ?_)
  rw [mul_pow,mul_assoc,← pow_succ]
  exact mul_le_mul_left (le_self_pow₀ hc (by norm_num)) _

/-- The bound in `L⁴` for a smooth array. -/
theorem face_four (hU : SmoothArray x.I U) {a : ℝ≥0∞} (ha : a < ⊤)
    (h₆ : x.leaves.mixed ⊤ 6 U ≤ a) (h₂ : x.leaves.mixed ⊤ 2 (grad x.C U) ≤ a) :
    x.faceNorm y 4 U ≤ ENNReal.ofReal (Fintype.card ι * max 1 (traceNumber κ.phase)) * a := by
  rw [← card_scale]
  refine (x.faceNorm_le_entries y hU (by norm_num)).trans (sum_entries_le fun b => ?_)
  have h₆' := (x.leaves.mixed_entry_le U b ⊤ 6).trans h₆
  have h₂' : x.leaves.mixed ⊤ 2 (grad x.C (single fun q => U q b)) ≤ a := by
    refine le_trans (eLpNorm_mono_enorm fun s => eLpNorm_mono_real fun z => ?_) h₂
    rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
    exact words_entry_le x.C _ U _ b
  have h := (x.P.face_traces x.datum.phases x.K y (hU b) hU).1 (h₆'.trans_lt ha)
  refine root_bound (ENNReal.one_le_ofReal.mpr (le_max_left _ _)) (h.trans ?_)
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    (pow_le_pow_left' h₆' 3)) h₂'

/-- The bound in `L²` for a smooth array. -/
theorem face_two (hU : SmoothArray x.I U) : x.faceNorm y 2 U ≤
    ENNReal.ofReal (traceNumber κ.phase) *
      (x.leaves.mixed ⊤ 2 U + x.leaves.mixed ⊤ (3/2) (grad x.C U)) :=
  (x.P.face_traces x.datum.phases x.K y (f := fun _ => 0) (SmoothScalar.constant 0) hU).2.1

/-- The bound in `L^∞` for a smooth array. -/
theorem face_top (hU : SmoothArray x.I U) :
    x.faceNorm y ⊤ U ≤ ENNReal.ofReal (Fintype.card ι * 1) * x.leaves.mixed ⊤ ⊤ U := by
  rw [← card_scale,ENNReal.ofReal_one,one_mul]
  exact (x.faceNorm_le_entries y hU le_top).trans (sum_entries_le fun b =>
    ((x.P.face_traces x.datum.phases x.K y (hU b) hU).2.2).trans (x.leaves.mixed_entry_le U b ⊤ ⊤))

theorem mixed_grad (q p : ℝ≥0∞) (r : ℕ) (U : x.M → ι → ℝ) :
    x.leaves.mixed q p (grad x.C (jet x.C r U)) = x.leaves.mixed q p (jet x.C (r + 1) U) :=
  congrArg (eLpNorm · q _) (funext (x.grad_jets p r U))

theorem leaf_measurable {r : ℕ} (hU : SmoothArray x.I U) (s : x.K.interval) :
    AEStronglyMeasurable (fun z : X => arrayNorm (jet x.C r U (x.leaves.map s z)))
      (x.leaves.measure s) :=
  (level_measurable (x.P.slab.level _).smooth.continuous (hU.jet r)).aestronglyMeasurable

theorem jets_joined {r : ℕ} (hU : SmoothArray x.I U) (hV : SmoothArray x.I V) (hp : 1 ≤ p)
    (s : x.K.interval) :
    x.jets p r (joined U V) s ≤ x.jets p r U s + x.jets p r V s :=
  joined_norm x.C _ (x.leaf_measurable hU s) (x.leaf_measurable hV s) hp

end Single

/-! ### Uniform bounds -/

/-- `‖d^r U‖_{L^p(H)} ≲ f` on all the faces of all data, with one constant. -/
def FaceBound (p : ℝ≥0∞) (r : ℕ) (U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ)
    (f : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞) : Prop :=
  (fun z : ForcingModel.{u₁,u₂,u₃} κ m × FaceLabel => z.1.faceNorm z.2 p (jet z.1.C r (U z.1))) ≲
    fun z => f z.1

variable {p : ℝ≥0∞} {r : ℕ} {U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ}
  {V : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι' → ℝ}
  {f f' : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞} (hU : ∀ x, SmoothArray x.I (U x))
  (hV : ∀ x, SmoothArray x.I (V x))

namespace FaceBound

theorem weaken (h : FaceBound p r U f) (hf : ∀ x, f x ≤ f' x) : FaceBound p r U f' :=
  Dominated.le_right h fun z => hf z.1

include hU

/-- Two consecutive bounds on the leaves give a bound in `L⁴` on the faces. -/
theorem four (h₆ : LeafBound 6 r U f) (h₂ : LeafBound 2 (r + 1) U f) (hf : ∀ x, f x < ⊤) :
    FaceBound 4 r U f := by
  obtain ⟨c₁,hc₁,h₁⟩ := (h₆.mixed ⊤).bound
  obtain ⟨c₂,hc₂,h₂⟩ := (h₂.mixed ⊤).bound
  refine .of_real (Fintype.card ((Fin r → Fin 3) × ι) * max 1 (traceNumber κ.phase) *
    max c₁ c₂) fun z => ?_
  have hc (c : ℝ) (h : c ≤ max c₁ c₂) : ENNReal.ofReal c * f z.1 ≤
      ENNReal.ofReal (max c₁ c₂) * f z.1 := mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
  refine (z.1.face_four z.2 ((hU z.1).jet r) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf z.1))
    ((h₁ z.1).trans (hc _ (le_max_left _ _))) ?_).trans_eq ?_
  · rw [mixed_grad]
    exact (h₂ z.1).trans (hc _ (le_max_right _ _))
  · rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]

/-- A bound on the leaves in `L^∞` holds on the faces. -/
theorem top (h : LeafBound ⊤ r U f) : FaceBound ⊤ r U f := by
  refine Dominated.trans ?_ ((h.mixed ⊤).comp Prod.fst)
  exact .of_real _ fun z => z.1.face_top z.2 ((hU z.1).jet r)

/-- The trace in `L²` of an array in `L^∞_t L²` with a gradient in `L^∞_t L^(3/2)`. -/
theorem two (h₂ : LeafBound 2 r U f) (h : LeafBound (3/2) (r + 1) U f) : FaceBound 2 r U f := by
  have h' := (h₂.mixed ⊤).add (h.mixed ⊤)
  refine Dominated.trans ?_ (h'.comp Prod.fst)
  refine .of_real (traceNumber κ.phase) fun z => (z.1.face_two z.2 ((hU z.1).jet r)).trans_eq ?_
  rw [mixed_grad]

end FaceBound

include hU hV in
/-- The bound for two arrays which are written as one. -/
theorem LeafBound.join (hp : 1 ≤ p) (h₁ : LeafBound p r U f) (h₂ : LeafBound p r V f) :
    LeafBound p r (fun x => joined (U x) (V x)) f := by
  obtain ⟨c₁,hc₁⟩ := h₁
  obtain ⟨c₂,hc₂⟩ := h₂
  refine ⟨c₁ + c₂,fun y => ((y.1.jets_joined (hU y.1) (hV y.1) hp y.2).trans
    (add_le_add (hc₁ y) (hc₂ y))).trans_eq ?_⟩
  rw [ENNReal.coe_add,add_mul]

theorem LeafBound.grad (h : LeafBound p (r + 1) U f) :
    LeafBound p r (fun x => Recovery.grad x.C (U x)) f :=
  Dominated.le_of (fun y => (y.1.jets_grad p r (U y.1) y.2).le) h

/-! ### The factors -/

/-- The array `(A, A₀, TB, dB)`. The entries of its jet of order `h` are the entries of `d^h A`,
`d^h A₀`, `d^h TB` and `d^(h+1) B`. -/
abbrev factors (x : ForcingModel.{u₁,u₂,u₃} κ m) :=
  Recovery.joined x.A (Recovery.joined x.A₀ (Recovery.joined x.TB (Recovery.grad x.C x.B')))

/-- The indices of the entries of `(A, A₀, TB, dB)`. -/
abbrev FactorIndex : Type := (Fin 3 × Fin 4 × Fin 4) ⊕ (Unit × Fin 4 × Fin 4) ⊕
  (Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 3 × Fin 4 × Fin 4)

theorem smooth_factors (x : ForcingModel.{u₁,u₂,u₃} κ m) : SmoothArray x.I x.factors :=
  x.smooth_A.joined (x.smooth_A₀.joined (x.smooth_TB.joined x.smooth_B'.grad))

theorem factors_row {h : ℕ} (hp : 1 ≤ p) (h₁ : LeafBound p h (fun x => x.A) f)
    (h₂ : LeafBound p h (fun x => x.A₀) f) (h₃ : LeafBound p h (fun x => x.TB) f)
    (h₄ : LeafBound p (h + 1) (fun x => x.B') f) : LeafBound p h (fun x => x.factors) f :=
  .join (fun x => x.smooth_A) (fun x => x.smooth_A₀.joined (x.smooth_TB.joined x.smooth_B'.grad))
    hp h₁ (.join (fun x => x.smooth_A₀) (fun x => x.smooth_TB.joined x.smooth_B'.grad) hp h₂
      (.join (fun x => x.smooth_TB) (fun x => x.smooth_B'.grad) hp h₃ h₄.grad))

variable {h : ℕ}

private theorem H_finite (hm : h ≤ m) (x : ForcingModel.{u₁,u₂,u₃} κ m) : x.H' h < ⊤ :=
  (x.budgets_lt_top hm).1

/-- The factor `d^h (A,A₀,TB,dB)` in `L⁴` of the faces costs the budget of the order `h`. -/
theorem factors_four (hm : h ≤ m) :
    FaceBound 4 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.factors) fun x => x.H' h := by
  refine .four (fun x => x.smooth_factors) ?_ ?_ (H_finite hm)
  · exact factors_row (by norm_num) (A_six hm) (A₀_six hm) (TB_six hm) (B_six hm)
  · exact factors_row (by norm_num) ((A_two h).weaken fun x => x.N_le_H h) (A₀_two (by simp) hm)
      ((TB_two h).weaken fun x => x.N_le_H h) ((B_two h).weaken fun x => x.N_le_H h)

/-- The factor `d^h (A,A₀,TB,dB)` in `L^∞` of the faces costs the budget of the order `h + 1`. -/
theorem factors_top (hm : h + 1 ≤ m) :
    FaceBound ⊤ h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.factors) fun x => x.H' (h + 1) :=
  .top (fun x => x.smooth_factors)
    (factors_row le_top (A_top hm) (A₀_top hm) (TB_top hm) (B_top hm))

end ForcingModel

end Curvature.Recovery
