import Curvature.Optical.Lapse.Bounds.Traces

/-!
# Lapse bounds from the provisional temporal connection

Proposition `st:first-optical:connection-lapse:estimates`. The low and the higher spatial bounds
hold on every leaf, so they bound the essential suprema in time, and the mixed bounds are integrated
in time. On a transported family of planes the weight `n ≤ 1` only decreases the bulk norm of the
lapse traces. A singleton interval has zero bulk norm and its supremum is the norm on one section.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Green.LogLapse (P dK)
open Harmonic (X volumeMeasure)

namespace Data

variable {s Λ η K s₀ s₁ : ℝ} (B : Data s Λ η) {t : ℝ} {f : ChartPoint → ℝ} {p : ℝ≥0∞}

/-- The leaf norm of a slab function, zero off the slab. -/
def valueNorm (f : ChartPoint → ℝ) (p : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ⨆ ht : t ∈ Icc 0 s, eLpNorm (fun x => f (t,x)) p (volumeMeasure (B.leaf_riemannian ht))

/-- The leaf norm of the third derivative `∇(∇²f)` of a slab function, zero off the slab. -/
def thirdNorm (f : ChartPoint → ℝ) (p : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ⨆ ht : t ∈ Icc 0 s, eLpNorm (dK (B.leaf_riemannian ht) (Tensor.hessian Initial.basis
    (B.leaf_riemannian ht).toSmoothMetric fun x => f (t,x))) p
      (volumeMeasure (B.leaf_riemannian ht))

theorem valueNorm_eq (ht : t ∈ Icc 0 s) : B.valueNorm f p t =
    eLpNorm (fun x => f (t,x)) p (volumeMeasure (B.leaf_riemannian ht)) := iSup_pos ht

theorem thirdNorm_eq (ht : t ∈ Icc 0 s) : B.thirdNorm f p t =
    eLpNorm (dK (B.leaf_riemannian ht) (Tensor.hessian Initial.basis
      (B.leaf_riemannian ht).toSmoothMetric fun x => f (t,x))) p
        (volumeMeasure (B.leaf_riemannian ht)) := iSup_pos ht

/-- A bound at every time bounds the essential supremum. -/
theorem time_sup {N : ℝ → ℝ≥0∞} {a : ℝ≥0∞} (h : ∀ t ∈ Icc 0 s, N t ≤ a) :
    eLpNorm N ⊤ (volume.restrict (Icc 0 s)) ≤ a := by
  rw [eLpNorm_exponent_top]
  exact essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono h)

/-- The nine ambient norms of the lapse, with essential suprema in time at exponent ∞. -/
def ambientSize : ℝ≥0∞ :=
  eLpNorm (B.gradientNorm B.n 2) ⊤ (volume.restrict (Icc 0 s)) +
    eLpNorm (B.gradientNorm B.n ⊤) ⊤ (volume.restrict (Icc 0 s)) +
    eLpNorm (B.hessianNorm B.n 2) ⊤ (volume.restrict (Icc 0 s)) +
    eLpNorm (B.hessianNorm B.n 3) ⊤ (volume.restrict (Icc 0 s)) +
    eLpNorm (B.thirdNorm B.n (3/2)) ⊤ (volume.restrict (Icc 0 s)) +
    eLpNorm (B.gradientNorm (B.dT B.n) 2) ⊤ (volume.restrict (Icc 0 s)) +
    eLpNorm (B.valueNorm (B.dT B.n) 6) ⊤ (volume.restrict (Icc 0 s)) +
    eLpNorm (B.gradientNorm (B.dT B.n) (42/13)) 2 (volume.restrict (Icc 0 s)) +
    eLpNorm (B.hessianNorm (B.dT B.n) (14/9)) 2 (volume.restrict (Icc 0 s))

namespace ChartFamily

variable {B} (Φ : B.ChartFamily K s₀ s₁) (v : ℝ)

/-- The measure `n dt dA_t` on the family of planes. -/
def flux : Measure ChartPoint := (Φ.sheet v).withDensity fun z => ENNReal.ofReal (B.n z)

/-- The three sectional norms at one time, of the full leaf tensors. -/
def sectionSize (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => B.gradientLength B.n (t,x)) 2 (Φ.area v t) +
    eLpNorm (fun x => B.hessianLength B.n (t,x)) 2 (Φ.area v t) +
      eLpNorm (fun x => B.dT B.n (t,x)) 4 (Φ.area v t)

theorem flux_le : Φ.flux v ≤ Φ.sheet v := by
  have h : (fun z => ENNReal.ofReal (B.n z)) ≤ᵐ[Φ.sheet v] fun _ => 1 := by
    filter_upwards [Φ.sheet_mem v] with z hz
    exact ENNReal.ofReal_le_one.mpr (B.lapse z ⟨Φ.mem hz.1,mem_univ _⟩).2
  refine (withDensity_mono h).trans (le_of_eq ?_)
  exact withDensity_one

/-- On a singleton interval the bulk norms vanish. -/
theorem flux_singleton (h : s₀ = s₁) : Φ.flux v = 0 := by
  rw [flux,Φ.sheet_singleton v h,withDensity_zero_left]

/-- On a singleton interval the supremum is the norm on the section. -/
theorem section_singleton (h : s₀ = s₁) :
    ⨆ t ∈ Icc s₀ s₁, Φ.sectionSize v t = Φ.sectionSize v s₀ := by
  have hJ : Icc s₀ s₁ = {s₀} := (congrArg (Icc s₀) h.symm).trans (Icc_self s₀)
  simp only [hJ]
  exact iSup_singleton

end ChartFamily
end Data

/-- **Proposition** `st:first-optical:connection-lapse:estimates`. The ambient constant depends on
Λ and the sectional constant on Λ and K, and both are chosen before the slab, the size, the data,
the interval, the charts and the level. `Φ.flux v` is the measure `n dt dA_t`. -/
theorem lapse_estimates (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    (∃ C : ℝ, 0 < C ∧ ∀ (s η : ℝ) (B : Data s Λ η), η ≤ provisionalThreshold Λ →
      B.ambientSize ≤ ENNReal.ofReal (C * η)) ∧
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ (s η : ℝ) (B : Data s Λ η), η ≤ provisionalThreshold Λ →
      ∀ (s₀ s₁ : ℝ) (Φ : B.ChartFamily K s₀ s₁) (v : ℝ),
        (⨆ t ∈ Icc s₀ s₁, Φ.sectionSize v t) +
          eLpNorm (B.gradientLength (B.dT B.n)) 2 (Φ.flux v) ≤ ENNReal.ofReal (C * η) ∧
        (s₀ = s₁ → eLpNorm (B.gradientLength (B.dT B.n)) 2 (Φ.flux v) = 0 ∧
          ⨆ t ∈ Icc s₀ s₁, Φ.sectionSize v t = Φ.sectionSize v s₀) := by
  constructor
  · obtain ⟨C₁,h₁,H₁⟩ := lapse_low Λ hΛ
    obtain ⟨C₂,h₂,H₂⟩ := lapse_spatial Λ hΛ
    obtain ⟨C₃,h₃,H₃⟩ := lapse_mixed_norms Λ hΛ
    refine ⟨5 * C₁ + 2 * C₂ + C₃,by positivity,fun s η B hη => ?_⟩
    have h₀ := B.range.1
    have L (t : ℝ) (ht : t ∈ Icc 0 s) := (H₁ s η B hη t ht).1
    have Q (t : ℝ) (ht : t ∈ Icc 0 s) := H₂ s η B hη t ht
    have e₁ : 0 ≤ C₁ * η := mul_nonneg h₁.le h₀
    have e₂ : 0 ≤ C₂ * η := mul_nonneg h₂.le h₀
    have e₃ : 0 ≤ C₃ * η := mul_nonneg h₃.le h₀
    have a₁ := Data.time_sup (a := ENNReal.ofReal (C₁ * η)) fun t ht =>
      (B.gradientNorm_eq (f := B.n) (p := 2) ht).trans_le
        ((((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add).trans (L t ht))
    have a₂ := Data.time_sup (a := ENNReal.ofReal (C₁ * η)) fun t ht =>
      (B.gradientNorm_eq (f := B.n) (p := ⊤) ht).trans_le
        ((((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add).trans (L t ht))
    have a₃ := Data.time_sup (a := ENNReal.ofReal (C₁ * η)) fun t ht =>
      (B.hessianNorm_eq (f := B.n) (p := 2) ht).trans_le
        (((le_add_self.trans le_self_add).trans le_self_add).trans (L t ht))
    have a₄ := Data.time_sup (a := ENNReal.ofReal (C₂ * η)) fun t ht =>
      (B.hessianNorm_eq (f := B.n) (p := 3) ht).trans_le (le_self_add.trans (Q t ht))
    have a₅ := Data.time_sup (a := ENNReal.ofReal (C₂ * η)) fun t ht =>
      (B.thirdNorm_eq (f := B.n) (p := 3/2) ht).trans_le (le_add_self.trans (Q t ht))
    have a₆ := Data.time_sup (a := ENNReal.ofReal (C₁ * η)) fun t ht =>
      (B.gradientNorm_eq (f := B.dT B.n) (p := 2) ht).trans_le
        ((le_add_self.trans le_self_add).trans (L t ht))
    have a₇ := Data.time_sup (a := ENNReal.ofReal (C₁ * η)) fun t ht =>
      (B.valueNorm_eq (f := B.dT B.n) (p := 6) ht).trans_le (le_add_self.trans (L t ht))
    rw [Data.ambientSize,add_assoc _ (eLpNorm (B.gradientNorm (B.dT B.n) (42/13)) 2 _)]
    refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      a₁ a₂) a₃) a₄) a₅) a₆) a₇) (H₃ s η B hη)).trans ?_
    rw [← ENNReal.ofReal_add e₁ e₁,← ENNReal.ofReal_add (by positivity) e₁,
      ← ENNReal.ofReal_add (by positivity) e₂,← ENNReal.ofReal_add (by positivity) e₂,
      ← ENNReal.ofReal_add (by positivity) e₁,← ENNReal.ofReal_add (by positivity) e₁,
      ← ENNReal.ofReal_add (by positivity) e₃]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · intro K hK
    obtain ⟨C,hC,H⟩ := lapse_traces Λ K hΛ hK
    refine ⟨C,hC,fun s η B hη s₀ s₁ Φ v => ⟨?_,fun h => ⟨?_,Φ.section_singleton v h⟩⟩⟩
    · refine le_trans ?_ (H s η B hη s₀ s₁ Φ v)
      exact add_le_add le_self_add (eLpNorm_mono_measure _ (Φ.flux_le v))
    · rw [Φ.flux_singleton v h,eLpNorm_measure_zero]

end Curvature.Optical.Lapse
