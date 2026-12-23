import Curvature.Strategy.FaceRecords.Inputs
import Curvature.Strategy.PrefixInputs.Result

/-!
# The running rows on the selected interval

For Steps 1 and 2 of `st:a28-optical-prefix:main`. A continuous bound `X_i(r) ≤ C_br η ≤ h/4` of the
three running rows on `[0,S]` contains the initial interval and the two continuation properties
with the numbers `b₁ = b₃ = h` and `b₂ = h + K₀η`. The rows of a prefix are the restrictions of the
rows of `[0,S]`, and with label charts they bound the three broad rows on every face of the prefix.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Strategy.PrefixWaves

open Initial.Annulus (CutoffInput Parameters)
open Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d r Λ : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}
    (I : Inputs P D hs S d z)

/-- The restriction to the full interval changes nothing. -/
theorem restrict_full (hS : S ∈ Ioc 0 S) : I.restrict hS = I := rfl

/-- The numbers `b₁ = b₃ = h` and `b₂ = h + K₀η` of the continuation. -/
def rowBound (h K₀ η : ℝ) : Fin 3 → ℝ := ![h,h + K₀*η,h]

theorem le_rowBound {h K₀ η : ℝ} (hη : 0 ≤ K₀*η) (i : Fin 3) : h ≤ rowBound h K₀ η i := by
  fin_cases i
  · exact le_rfl
  · exact le_add_of_nonneg_right hη
  · exact le_rfl

/-- The conclusions of `st:a28-optical-prefix:main` on the three running rows `X_i` of
`st:fd152-4:rows` on `[0,S]`. -/
structure RowControl (h K₀ Cbr : ℝ) : Prop where
  finite : ∀ i, ∀ r ∈ Icc 0 S, I.runningRow i r < ⊤
  monotone : ∀ i, MonotoneOn (I.runningRow i) (Icc 0 S)
  continuous : ∀ i, ContinuousOn (I.runningRow i) (Icc 0 S)
  /-- The bounds `X_i ≤ b_i` hold on `[0,s₀]` for some `0 < s₀ < S`. -/
  initial : ∃ s₀ ∈ Ioo 0 S, ∀ i, ∀ r ∈ Icc 0 s₀,
    I.runningRow i r ≤ ENNReal.ofReal (rowBound h K₀ z.η i)
  /-- (a) A bound on `(0,q)` holds at q. -/
  closed : ∀ q ∈ Ioc 0 S, ∀ i, (∀ r ∈ Ioo 0 q,
    I.runningRow i r ≤ ENNReal.ofReal (rowBound h K₀ z.η i)) →
      I.runningRow i q ≤ ENNReal.ofReal (rowBound h K₀ z.η i)
  /-- (b) The bound with `b_i/2` at q gives the bound with `b_i` on a longer interval in `[0,S]`. -/
  extend : ∀ q ∈ Ioc 0 S, ∀ i, I.runningRow i q ≤ ENNReal.ofReal (rowBound h K₀ z.η i / 2) →
    ∃ a > 0, ∀ r ∈ Icc q (q+a) ∩ Icc 0 S,
      I.runningRow i r ≤ ENNReal.ofReal (rowBound h K₀ z.η i)
  bound : ∀ i, ∀ r ∈ Icc 0 S, I.runningRow i r ≤ ENNReal.ofReal (Cbr * z.η)
  size : Cbr * z.η ≤ h/4

variable {I}

/-- The improved bound of continuous rows contains all other conclusions. -/
theorem row_control {h K₀ Cbr : ℝ} (hK₀ : 0 ≤ K₀) (hC : 0 ≤ Cbr) (hh : 4 * Cbr * z.η ≤ h)
    (hc : ∀ i, ContinuousOn (I.runningRow i) (Icc 0 S))
    (hb : ∀ i, ∀ r ∈ Icc 0 S, I.runningRow i r ≤ ENNReal.ofReal (Cbr * z.η)) :
    RowControl I h K₀ Cbr := by
  have hη : 0 ≤ z.η := z.η_mem.1.le
  have hS : 0 < S := I.toFramed.length
  have hs : Cbr * z.η ≤ h/4 := by linarith
  have h₀ : 0 ≤ h := by nlinarith [mul_nonneg hC hη]
  have key (i : Fin 3) (r : ℝ) (hr : r ∈ Icc 0 S) :
      I.runningRow i r ≤ ENNReal.ofReal (rowBound h K₀ z.η i) :=
    (hb i r hr).trans (ENNReal.ofReal_le_ofReal
      ((by linarith : Cbr * z.η ≤ h).trans (le_rowBound (mul_nonneg hK₀ hη) i)))
  exact {
    finite := fun i r hr => (hb i r hr).trans_lt ENNReal.ofReal_lt_top
    monotone := fun i => (runningRow_mono I.transported i).monotoneOn _
    continuous := hc
    initial := ⟨S/2,⟨by linarith,by linarith⟩,fun i r hr => key i r ⟨hr.1,by linarith [hr.2]⟩⟩
    closed := fun q hq i _ => key i q ⟨hq.1.le,hq.2⟩
    extend := fun q _ i _ => ⟨S,hS,fun r hr => key i r hr.2⟩
    bound := hb
    size := hs }

/-- The rows of a prefix are the rows of the whole interval. -/
theorem restrict_rows (hc : Compared I.toFramed Λ) (hr : r ∈ Ioc 0 S) {s : ℝ} (hs' : s ∈ Icc 0 r)
    (i : Fin 3) : (I.restrict hr).runningRow i s = I.runningRow i s :=
  (RowAgreement.geometry_rows I.toGeometry (I.restrict hr).toGeometry hc (hc.cut hr)
    (I.restrict_agree hr) hs' i).symm

/-- On inputs with label charts the running rows at the last time bound the broad rows on every
face. -/
theorem broad_rows {hc : Compared I.toFramed Λ} (L : LabelCharts (I.uniformDatum hc)) {B : ℝ}
    (h : ∀ i, I.runningRow i S ≤ ENNReal.ofReal B) : BroadRows I B where
  rays σ θ v := (le_iSup₂_of_le σ θ (le_iSup (fun c => rayRow I.transported σ θ c S) v)).trans (h 0)
  energies σ θ v := by
    have h₁ := h 1
    rw [Inputs.runningRow,runningRow_second L I.toFramed.length le_rfl] at h₁
    exact (le_iSup₂_of_le σ θ (le_iSup (fun c => energyRow I.transported σ θ c S) v)).trans h₁
  shear σ θ v :=
    (le_iSup₂_of_le σ θ (le_iSup (fun c => shearRow I.transported σ θ c S) v)).trans (h 2)

end Curvature.Strategy.PrefixWaves
