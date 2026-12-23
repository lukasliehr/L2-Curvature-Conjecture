import Curvature.Strategy.PrefixInputs.Result
import Curvature.Strategy.Provisional.Bootstrap.Choices

/-!
# The continuation argument

Steps 2 and 3 of `st:fd152-4:bootstrap` for arbitrary prefix inputs on `[0,S]` with the bounds of
`st:a28-optical-prefix:tails` and with normal and qualitative records on every positive prefix. The
rows of a prefix are the rows of the whole interval. The sum `Y = X₁+X₂` is a continuous real
function with `Y(0) ≤ h/4`. If it reached `h` at some `q`, the improvement on `[0,q]` would give
`Y(q) ≤ 2C_brη ≤ h/2`. So `Y(S) < h`, and the improvement holds on every positive prefix.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d d₀ Λ r : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {I : Inputs P D hs S d z}

/-- The rows of the restricted inputs are the rows of the inputs. -/
theorem Inputs.runningRow_restrict (hc : Compared I.toFramed Λ) (hr : r ∈ Ioc 0 S) {s : ℝ}
    (hs' : s ∈ Icc 0 r) (i : Fin 3) : (I.restrict hr).runningRow i s = I.runningRow i s :=
  (RowAgreement.geometry_rows I.toGeometry (I.restrict hr).toGeometry hc (hc.cut hr)
    (I.restrict_agree hr) hs' i).symm

/-- A continuous nonnegative quantity which is less than `h` at time zero and cannot take the value
`h` at a positive time is less than `h` on the whole interval. -/
theorem lt_of_never {Y : ℝ → ℝ} {h : ℝ} (hS : 0 ≤ S) (hY : ContinuousOn Y (Icc 0 S)) (h0 : Y 0 < h)
    (hn : ∀ q ∈ Ioc 0 S, Y q ≠ h) : Y S < h := by
  by_contra hlt
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc hS hY ⟨h0.le,not_lt.mp hlt⟩
  refine hn q ⟨hq.1.lt_of_ne ?_,hq.2⟩ he
  rintro rfl
  exact h0.ne he

/-- The rows and the outputs on every prefix, for constants with the improvement property. -/
theorem BootstrapConstants.Improves.continuation {k : BootstrapConstants d₀} (hk : k.Improves P)
    (hc : Compared I.toFramed Λ) {K : ℝ} (hT : TailBounds I.transported K)
    (hrec : ∀ (r : ℝ) (hr : r ∈ Ioc 0 S), ∃ N : NormalRecord (I.restrict hr) d₀,
      Nonempty ((I.restrict hr).Qualitative N.comparison))
    {h : ℝ} (hh : 0 < h) (hsize : h ≤ k.size) (hη : z.η ≤ k.threshold)
    (hbr : 4 * k.broad * z.η ≤ h) :
    (∀ i, Monotone (I.runningRow i) ∧ ContinuousOn (I.runningRow i) (Icc 0 S) ∧
      ∀ r ∈ Icc 0 S, I.runningRow i r < ⊤ ∧
        I.runningRow i r ≤ ENNReal.ofReal (k.broad * z.η)) ∧
    ∀ (r : ℝ) (hr : r ∈ Ioc 0 S) (N : NormalRecord (I.restrict hr) d₀)
      (R : (I.restrict hr).Qualitative N.comparison), PrefixBootstrap k h (I.restrict hr) N R := by
  have hS : 0 < S := I.toFramed.length
  have hS' : S ∈ Ioc 0 S := ⟨hS,le_rfl⟩
  have hη₀ : 0 < z.η := z.η_mem.1
  have hb₀ : 0 ≤ k.broad * z.η := mul_nonneg (zero_le_one.trans k.one_broad) hη₀.le
  obtain ⟨N,⟨R⟩⟩ := hrec S hS'
  obtain ⟨hcap,h₀⟩ := hk.caps D hs (I.restrict hS') N R hη
  obtain ⟨D₁,hD₁⟩ := R.comparison
  rw [Inputs.runningRow_restrict hc hS' ⟨le_rfl,hS.le⟩] at h₀
  have hrows : RowConclusions I.transported K (max 1 K) :=
    (row_continuity (I.uniformDatum hc) (hT.rowAssumptions ENNReal.ofReal_lt_top
      fun σ θ v => by
        have h₁ := hcap.cap_norms hD₁ σ θ v
        exact ⟨⟨(le_self_add.trans le_self_add).trans h₁,(le_add_self.trans le_self_add).trans h₁⟩,
          (le_self_add.trans le_add_self).trans h₁,(le_add_self.trans le_add_self).trans h₁⟩)).1
  let Y : ℝ → ℝ := fun r => (I.runningRow 0 r).toReal + (I.runningRow 1 r).toReal
  have hY : ContinuousOn Y (Icc 0 S) := (hrows.continuous_real 0).add (hrows.continuous_real 1)
  have hsum (r : ℝ) (hr : r ∈ Icc 0 S) :
      I.runningRow 0 r + I.runningRow 1 r = ENNReal.ofReal (Y r) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hrows.finite 0 r hr).ne,ENNReal.ofReal_toReal (hrows.finite 1 r hr).ne]
  have key (r : ℝ) (hr : r ∈ Ioc 0 S) (hYr : Y r ≤ h) (N : NormalRecord (I.restrict hr) d₀)
      (R : (I.restrict hr).Qualitative N.comparison) :
      (∀ i, I.runningRow i r ≤ ENNReal.ofReal (k.broad * z.η)) ∧
        PrefixBootstrap k h (I.restrict hr) N R := by
    have hr' : r ∈ Icc 0 r := ⟨hr.1.le,le_rfl⟩
    obtain ⟨h₁,h₂⟩ := hk.improve D hs (I.restrict hr) N R hh hsize hη hbr (by
      rw [Inputs.runningRow_restrict hc hr hr',Inputs.runningRow_restrict hc hr hr',
        hsum r ⟨hr.1.le,hr.2⟩]
      exact ENNReal.ofReal_le_ofReal hYr)
    exact ⟨fun i => (Inputs.runningRow_restrict hc hr hr' i).symm.trans_le (h₁ i),h₂⟩
  have hreal {i : Fin 3} {r : ℝ} (h₁ : I.runningRow i r ≤ ENNReal.ofReal (k.broad * z.η)) :
      (I.runningRow i r).toReal ≤ k.broad * z.η := by
    have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
    rwa [ENNReal.toReal_ofReal hb₀] at h₂
  have hYS : Y S < h := by
    refine lt_of_never hS.le hY ?_ fun q hq he => ?_
    · have h₁ : Y 0 = (I.runningRow 1 0).toReal := by
        change (I.runningRow 0 0).toReal + (I.runningRow 1 0).toReal = _
        rw [show I.runningRow 0 0 = 0 from (runningRow_zero I.transported).1,ENNReal.toReal_zero,
          zero_add]
      have h₂ := hreal h₀
      rw [h₁]
      linarith
    · obtain ⟨N,⟨R⟩⟩ := hrec q hq
      have h₁ := (key q hq he.le N R).1
      have h₂ : Y q ≤ k.broad * z.η + k.broad * z.η := add_le_add (hreal (h₁ 0)) (hreal (h₁ 1))
      linarith
  have hall := (key S hS' hYS.le N R).1
  refine ⟨fun i => ⟨hrows.monotone i,hrows.continuous i,fun r hr => ⟨hrows.finite i r hr,
    (hrows.monotone i hr.2).trans (hall i)⟩⟩,fun r hr N R => (key r hr ?_ N R).2⟩
  refine le_trans (add_le_add ?_ ?_) hYS.le
  · exact ENNReal.toReal_mono (hrows.finite 0 S ⟨hS.le,le_rfl⟩).ne (hrows.monotone 0 hr.2)
  · exact ENNReal.toReal_mono (hrows.finite 1 S ⟨hS.le,le_rfl⟩).ne (hrows.monotone 1 hr.2)

end Curvature.Strategy.Provisional
