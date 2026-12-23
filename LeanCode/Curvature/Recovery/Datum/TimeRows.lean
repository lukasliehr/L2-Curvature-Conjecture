import Curvature.Recovery.Datum.FaceBounds
import Curvature.Recovery.Order.LeafCalculus

/-!
# Linear images, products and time integrals of the arrays of the datum

The calculus behind `st:fd178-1:time-norms`. The rows `LeafBound` are stable under constant linear
maps and under products, where the derivatives are distributed by the Leibniz rule and every pair
of orders may use its own exponents. The rows `TimeBound` for `L^q_t L^p` have the same linear
rules. The scalar inequality (i) of the datum turns a bound of `d^(r+1) U` in `L²_t L²` into a bound
of `d^r U` in `L²_t L⁶`, on the set of times with finite norms.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.ForcingModel

open DivCurl (arrayNorm arrayNorm_nonneg)
open Leafwise (Regular size size_add size_mono size_mul size_sum)
open Optical.FixedFace (Dominated)
open SliceMeasurable (timeMeasure)

variable {κ : ForcingConstants} {m : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
  {p q : ℝ≥0∞} {r : ℕ} {U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ}
  {V : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι' → ℝ}
  {f f' : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞}

/-! ### Linear maps and products on the leaves -/

/-- The length of `d^r U` at the points of all the leaves of all data. -/
def lengths (U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ) (r : ℕ)
    (z : Σ _ : (Σ x : ForcingModel.{u₁,u₂,u₃} κ m, x.K.interval), Harmonic.X) : ℝ≥0∞ :=
  ‖arrayNorm (jet z.1.1.C r (U z.1.1) (z.1.1.leaves.map z.1.2 z.2))‖ₑ

theorem lengths_regular (hU : ∀ x, SmoothArray x.I (U x)) (r : ℕ) : Regular (lengths U r) := by
  intro y
  have h : Measurable fun z : Harmonic.X =>
      arrayNorm (jet y.1.C r (U y.1) (y.1.leaves.map y.2 z)) :=
    level_measurable (y.1.P.slab.level _).smooth.continuous ((hU y.1).jet r)
  exact h.enorm

theorem size_lengths (p : ℝ≥0∞) (U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ) (r : ℕ) :
    size (fun y : Σ x : ForcingModel.{u₁,u₂,u₃} κ m, x.K.interval => y.1.leaves.measure y.2) p
      (lengths U r) = fun y => y.1.jets p r (U y.1) y.2 :=
  funext fun y => eLpNorm_enorm fun z : Harmonic.X =>
    arrayNorm (jet y.1.C r (U y.1) (y.1.leaves.map y.2 z))

theorem jets_linear (hU : ∀ x, SmoothArray x.I (U x)) (Φ : (ι → ℝ) →ₗ[ℝ] ι' → ℝ) (p : ℝ≥0∞)
    (r : ℕ) : (fun y : Σ x : ForcingModel.{u₁,u₂,u₃} κ m, x.K.interval =>
      y.1.jets p r (fun q => Φ (U y.1 q)) y.2) ≲ fun y => y.1.jets p r (U y.1) y.2 := by
  rw [← size_lengths p U r,← size_lengths p (fun x q => Φ (U x q)) r]
  refine size_mono (lengths_regular hU r) (.of_real (linearBound Φ) fun z => ?_) p
  rw [lengths,lengths,Real.enorm_of_nonneg (arrayNorm_nonneg _),
    Real.enorm_of_nonneg (arrayNorm_nonneg _),← ENNReal.ofReal_mul (linearBound_nonneg Φ)]
  exact ENNReal.ofReal_le_ofReal (words_linear_le z.1.1.C _ Φ (hU z.1.1) _)

theorem LeafBound.linear (hU : ∀ x, SmoothArray x.I (U x)) (Φ : (ι → ℝ) →ₗ[ℝ] ι' → ℝ)
    (h : LeafBound p r U f) : LeafBound p r (fun x q => Φ (U x q)) f :=
  (jets_linear hU Φ p r).trans h

/-- The rule for products. Every pair `a+b = r` of orders may use its own exponents. -/
theorem LeafBound.tensor (hp : 1 ≤ p) (hU : ∀ x, SmoothArray x.I (U x))
    (hV : ∀ x, SmoothArray x.I (V x)) (key : ∀ a b, a + b = r → ∃ p₁ p₂ : ℝ≥0∞,
      p₁⁻¹ + p₂⁻¹ = p⁻¹ ∧ ∃ F F' : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞,
        LeafBound p₁ a U F ∧ LeafBound p₂ b V F' ∧ (fun x => F x * F' x) ≲ f) :
    LeafBound p r (fun x => tensorField (U x) (V x)) f := by
  have h₁ : lengths (fun x => tensorField (U x) (V x)) r ≲
      fun z => ∑ e ∈ Finset.antidiagonal r, lengths U e.1 z * lengths V e.2 z :=
    .of_real ((3 ^ r * (Fintype.card ι * Fintype.card ι') * 2 ^ r : ℕ) : ℝ) fun z => by
      have h := jet_tensor z.1.1.C (hU z.1.1) (hV z.1.1) r (z.1.1.leaves.map z.1.2 z.2)
      have h' : ENNReal.ofReal (leibniz z.1.1.C r (U z.1.1) (V z.1.1)
          (z.1.1.leaves.map z.1.2 z.2)) =
          ∑ e ∈ Finset.antidiagonal r, lengths U e.1 z * lengths V e.2 z := by
        rw [leibniz,ENNReal.ofReal_sum_of_nonneg fun e _ => jetPair_nonneg _ _ _ _ e]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [lengths,lengths,Real.enorm_of_nonneg (arrayNorm_nonneg _),
          Real.enorm_of_nonneg (arrayNorm_nonneg _),← ENNReal.ofReal_mul (arrayNorm_nonneg _)]
        rfl
      rw [← h',lengths,Real.enorm_of_nonneg (arrayNorm_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h
  have h₂ : ∀ e ∈ Finset.antidiagonal r, Regular fun z => lengths U e.1 z * lengths V e.2 z :=
    fun e _ => (lengths_regular hU e.1).mul (lengths_regular hV e.2)
  have h₃ : size (fun y : Σ x : ForcingModel.{u₁,u₂,u₃} κ m, x.K.interval =>
      y.1.leaves.measure y.2) p (fun z => ∑ e ∈ Finset.antidiagonal r,
        lengths U e.1 z * lengths V e.2 z) ≲ fun y => f y.1 := by
    refine size_sum hp _ h₂ fun e he => ?_
    obtain ⟨p₁,p₂,hr,F,F',h₁,h₂,h⟩ := key e.1 e.2 (Finset.mem_antidiagonal.mp he)
    refine (size_mul hr (lengths_regular hU e.1) (lengths_regular hV e.2)
      (F := fun y => F y.1) (G := fun y => F' y.1) ?_ ?_).trans
        (h.comp fun y : Σ x : ForcingModel.{u₁,u₂,u₃} κ m, x.K.interval => y.1)
    · rw [size_lengths]
      exact h₁
    · rw [size_lengths]
      exact h₂
  have h := (size_mono (.sum _ h₂) h₁ p).trans h₃
  rw [size_lengths] at h
  exact h

/-! ### Time integrals -/

/-- `‖d^r U‖_{L^q_t L^p} ≲ f` over the cuts of all data, with one constant. -/
def TimeBound (q p : ℝ≥0∞) (r : ℕ) (U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ)
    (f : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞) : Prop :=
  (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.mixed q p (jet x.C r (U x))) ≲ f

/-- The slice norms as functions of the time. -/
def slices (p : ℝ≥0∞) (r : ℕ) (U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ)
    (z : Σ x : ForcingModel.{u₁,u₂,u₃} κ m, x.K.interval) : ℝ≥0∞ := z.1.jets p r (U z.1) z.2

theorem slices_regular (hU : ∀ x, SmoothArray x.I (U x)) (p : ℝ≥0∞) (r : ℕ) :
    Regular (slices p r U) := by
  intro x
  have h : Measurable (x.leaves.slice p (jet x.C r (U x))) :=
    x.P.slab.measurable_over x.K ((hU x).jet r) p
  exact h

theorem timeBound_iff : TimeBound q p r U f ↔
    size (fun x : ForcingModel.{u₁,u₂,u₃} κ m => timeMeasure x.K.interval) q (slices p r U) ≲ f :=
  Iff.rfl

theorem LeafBound.time (h : LeafBound p r U f) (q : ℝ≥0∞) : TimeBound q p r U f := h.mixed q

namespace TimeBound

theorem weaken (h : TimeBound q p r U f) (hf : ∀ x, f x ≤ f' x) : TimeBound q p r U f' :=
  Dominated.le_right h hf

theorem linear (hU : ∀ x, SmoothArray x.I (U x)) (Φ : (ι → ℝ) →ₗ[ℝ] ι' → ℝ)
    (h : TimeBound q p r U f) : TimeBound q p r (fun x q => Φ (U x q)) f :=
  (size_mono (slices_regular hU p r) (jets_linear hU Φ p r) q).trans h

theorem join (hq : 1 ≤ q) (hp : 1 ≤ p) (hU : ∀ x, SmoothArray x.I (U x))
    (hV : ∀ x, SmoothArray x.I (V x)) (h₁ : TimeBound q p r U f) (h₂ : TimeBound q p r V f) :
    TimeBound q p r (fun x => joined (U x) (V x)) f :=
  .le_of (fun x => Leafwise.size_le (μ := fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
      timeMeasure x.K.interval) (f := slices p r fun x => joined (U x) (V x))
      (g := fun z => slices p r U z + slices p r V z)
      (fun z => z.1.jets_joined (hU z.1) (hV z.1) hp z.2) q x)
    (size_add hq (slices_regular hU p r) (slices_regular hV p r) h₁ h₂)

/-- A function with a finite norm in `L²` is finite almost everywhere. -/
theorem finite_ae {T : Type*} [MeasurableSpace T] {ν : Measure T} {f : T → ℝ≥0∞}
    (hf : AEMeasurable f ν) (h : eLpNorm f 2 ν < ⊤) : ∀ᵐ s ∂ν, f s < ⊤ := by
  have h₁ := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top).mp h
  filter_upwards [ae_lt_top' (hf.enorm.pow_const _) h₁.ne] with s hs
  exact lt_top_iff_ne_top.mpr fun h => by simp [h] at hs

/-- The scalar inequality (i) on the set of times with finite norms, squared and integrated. -/
theorem six (hU : ∀ x, SmoothArray x.I (U x)) (h₀ : TimeBound 2 2 r U f') (hf' : ∀ x, f' x < ⊤)
    (h₁ : TimeBound 2 2 (r + 1) U f) : TimeBound 2 6 r U f := by
  have h' : TimeBound 2 2 r U f' := h₀
  obtain ⟨c,hc⟩ := h₀
  refine Dominated.trans ?_ h₁
  set K : ℝ := Fintype.card ((Fin r → Fin 3) × ι) * κ.low
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) low_nonneg
  refine .of_real (K + 1) fun x => ?_
  have hfin := finite_ae (x.P.slab.measurable_over x.K ((hU x).jet r) 2).aemeasurable
    ((hc x).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hf' x)))
  have hm : Measurable fun s => x.jets 2 (r + 1) (U x) s :=
    x.P.slab.measurable_over x.K ((hU x).jet (r + 1)) 2
  refine (eLpNorm_mono_enorm_ae (g := fun s => ENNReal.ofReal (K + 1) *
    x.jets 2 (r + 1) (U x) s) ?_).trans_eq (extended_norm_scale hm.aemeasurable _ 2)
  filter_upwards [hfin] with s hs
  rcases eq_or_ne (x.jets 2 (r + 1) (U x) s) ⊤ with h | h
  · rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']
    exact le_top
  · have h₁ := lt_top_iff_ne_top.mpr h
    rw [← grad_jets] at h₁
    refine ((x.datum.inputs s).array_six ((hU x).jet r) (.inl hs) h₁).trans ?_
    rw [enorm_eq_self,← grad_jets]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end TimeBound

end Curvature.Recovery.ForcingModel
