import Curvature.Harmonic.Exterior.Low.Norms
import Curvature.WaveAtlas.Notation.Spaces
import Curvature.Weighted.FilledMetric

/-!
# Coordinate norms in the fixed restart construction

Part 20, `st:fd204-2:norms`. The two Hilbert norms use the existing
multi-index spaces. The separate Lᵖ sizes use a single Euclidean array
length, including for the ordered derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart

export Weighted (X Region vol ball exterior weight weightedNorm unweightedNorm)
export Weighted.FilledMetric (χ χR)

def ballAt (x : X) (r : ℝ) : Region := ⟨Metric.ball x r, Metric.isOpen_ball⟩

theorem ballAt_zero (r : ℝ) : ballAt 0 r = ball r :=
  SetLike.ext' (WaveAtlas.ball_eq r).symm

theorem coordinates (r : ℝ) (x : X) :
    (x ∈ exterior r ↔ r < ‖x‖) ∧ weight x = Real.sqrt (1 + ‖x‖^2) ∧
    χR r x = χ (r⁻¹ • x) := ⟨Iff.rfl,rfl,rfl⟩

/-- Euclidean metric in the full nine-entry matrix space. -/
abbrev I : RicciCoordinates.Mat 3 := 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {f g : X → E}

/-- Ordered partials use every word of length `j`. -/
abbrev D (j : ℕ) (f : X → E) := Harmonic.LimitNotation.classicalArray j f

theorem D_zero (f : X → E) (x : X) (σ : Weighted.StringIndex 0) : D 0 f x σ = f x := by
  change Sobolev.directional (Weighted.directions σ) f x = _
  simp [Weighted.directions,Sobolev.directional]

theorem D_succ (j : ℕ) (f : X → E) (x : X) (σ : Weighted.StringIndex (j+1)) :
    D (j+1) f x σ = fderiv ℝ (fun y => D j f y (fun i => σ i.succ)) x (Sobolev.axis (σ 0)) := by
  change Sobolev.directional (Weighted.directions σ) f x = _
  rw [Weighted.directions,List.ofFn_succ,List.map_cons,Sobolev.directional]
  rfl

theorem D_sq (j : ℕ) (f : X → E) (x : X) :
    ‖D j f x‖ ^ 2 = ∑ σ : Weighted.StringIndex j, ‖D j f x σ‖ ^ 2 :=
  Harmonic.LimitNotation.classicalArray_sq j f x

omit [NormedSpace ℝ E] in
def lp (Ω : Region) (f : X → E) (p : ℝ≥0∞) := eLpNorm f p (vol Ω)

omit [NormedSpace ℝ E] in
theorem lp_length (Ω : Region) (f : X → E) (p : ℝ≥0∞) :
    lp Ω f p = eLpNorm (fun x => ‖f x‖) p (vol Ω) :=
  (eLpNorm_norm _).symm

omit [NormedSpace ℝ E] in
theorem lp_top (Ω : Region) (f : X → E) :
    lp Ω f ⊤ = essSup (fun x => ‖f x‖ₑ) (vol Ω) := eLpNorm_exponent_top

omit [NormedSpace ℝ E] in
theorem lp_full (f : X → E) (p : ℝ≥0∞) : lp ⊤ f p = eLpNorm f p volume := by
  rw [lp,Weighted.vol_top]

theorem real_size {a : ℝ≥0∞} (ha : a < ⊤) : ENNReal.ofReal a.toReal = a :=
  ENNReal.ofReal_toReal ha.ne

theorem D_ae [CompleteSpace E] (hf : ContDiffOn ℝ ∞ f Ω) (j : ℕ) :
    D j f =ᵐ[vol Ω] Weighted.ordered Ω j f :=
  (Harmonic.ExteriorChart.ordered_classical hf j).symm

theorem norms_congr [CompleteSpace E] {m : ℕ} (hf : Weighted.LocalSobolev Ω m f)
    (he : f =ᵐ[vol Ω] g) (δ : ℝ) (p : ℝ≥0∞) :
    weightedNorm Ω m δ f = weightedNorm Ω m δ g ∧
    unweightedNorm Ω m f = unweightedNorm Ω m g ∧ lp Ω f p = lp Ω g p :=
  ⟨hf.norm_congr he,hf.unweighted_congr he,eLpNorm_congr_ae he⟩

/-- Each component and multi-index occurs exactly once in the Hilbert sums. -/
theorem hilbert_squares {V ι : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    {u : X → V} (hu : ContDiffOn ℝ ∞ u Ω) (m : ℕ) (δ : ℝ) :
    unweightedNorm Ω m u ^ 2 = ∑ i, ∑ α : Weighted.JetIndex m, ∫⁻ x in (Ω : Set X),
      ‖Weighted.derivative Ω α.val (fun y => Weighted.coordinate b i (u y)) x‖ₑ ^ 2 ∧
    weightedNorm Ω m δ u ^ 2 = ∑ i, ∑ α : Weighted.JetIndex m, ∫⁻ x in (Ω : Set X),
      ENNReal.ofReal (weight x ^ (2 * Weighted.exponent δ α.val)) *
        ‖Weighted.derivative Ω α.val (fun y => Weighted.coordinate b i (u y)) x‖ₑ ^ 2 := by
  have h := Weighted.classical_localSobolev
    (hu.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
  exact ⟨WaveAtlas.ordinary_sq b h,WaveAtlas.weighted_sq b h δ⟩

variable {ι : Type*}

/-- One real bound works for the entire family, including an empty family. -/
def Uniform (a : ι → ℝ≥0∞) : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ i, a i ≤ ENNReal.ofReal B

theorem uniform_iff (a : ι → ℝ≥0∞) : Uniform a ↔ (⨆ i, a i) < ⊤ := by
  constructor
  · rintro ⟨B,_,hB⟩
    exact (iSup_le hB).trans_lt ENNReal.ofReal_lt_top
  · intro h
    exact ⟨_,ENNReal.toReal_nonneg,fun i => by rw [real_size h]; exact le_iSup a i⟩

/-- Derivative bounds can depend on the order, never on the family index. -/
def AllOrders (a : ℕ → ι → ℝ≥0∞) : Prop := ∀ j, Uniform (a j)

theorem allOrders_iff (a : ℕ → ι → ℝ≥0∞) :
    AllOrders a ↔ ∀ j, (⨆ i, a j i) < ⊤ :=
  forall_congr' fun j => uniform_iff (a j)

end Curvature.Restart
