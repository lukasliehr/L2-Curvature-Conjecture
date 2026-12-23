import Curvature.Coulomb.Initial.TemporalBound.Arrays
import Curvature.Coulomb.Initial.TemporalBound.Rows
import Curvature.Elliptic.ScalarChart.Inverse

/-!
# Absorption in the energy bound for the temporal connection

For `st:fd038-2:initial-connection`. With `M = ‖A₀‖₆ + ‖DA₀‖₂ < ∞` the source of the equation for
`A₀` has size `C s (s + M)` in the three rows. The energy bound gives `M ≤ C s (s + M)`, and for
small s the term with M is absorbed. The second energy bound and the small chart bound then give
the remaining norms.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Matrix
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Initial.TemporalBound

open Harmonic (X)
open Connection
open Connection.Temporal (VacuumChart SlabFrame mul_ofReal add_ofReal ofNat_ofReal)
open Connection.Temporal.ChartEnergy (chart_energy)
open Connection.Temporal.LeafEquation (scalar_product exponents)
open Connection.Temporal.VacuumChart (setting)
open Elliptic.ReferenceChart (Pair classicalD)
open Elliptic.ScalarChart (Metric Weak)
open Elliptic.ScalarChart.Inverse (Small C₀ C₀_pos)
open Optical
open Optical.NormalData (Event)
open Sobolev (classicalGradient)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {V : VacuumChart} {E : Fin 3 → Event → X} (h : SlabFrame V.space E) (r : V.J)

theorem entries_sum {q : Unit × Pair → ℝ≥0∞} {b : ℝ} (hb : ∀ k, q k ≤ ENNReal.ofReal b) :
    ∑ k, q k ≤ ENNReal.ofReal (6 * b) := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hb k).trans_eq ?_
  rw [show (Finset.univ : Finset (Unit × Pair)).card = 6 from by decide,nsmul_eq_mul,
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

section Entries

theorem entry_gradient (k : Unit × Pair) :
    Continuous (classicalGradient (leafEntry h r k)) :=
  (Elliptic.classicalGradient_smooth (leafEntry_smooth h r k)).continuous

theorem entry_frame (k : Unit × Pair) :
    ContDiff ℝ ∞ (classicalD (frameMatrix E r) (leafEntry h r k)) :=
  Elliptic.ReferenceChart.classicalD_smooth (frame_smooth h r) (leafEntry_smooth h r k)

theorem value_bound {p : ℝ≥0∞} (hp : 1 ≤ p) {b : ℝ}
    (hb : ∀ k, eLpNorm (leafEntry h r k) p volume ≤ ENNReal.ofReal b) :
    eLpNorm (fun x : X => (setting h).temporalEntries (r,x)) p volume ≤
      ENNReal.ofReal (6 * b) := by
  refine (array_sum hp (G := leafEntry h r)
    (fun k => (leafEntry_smooth h r k).continuous.aestronglyMeasurable) fun x => ?_).trans
      (entries_sum hb)
  refine (root_sum (norm_nonneg _) (fun k => norm_nonneg _) ?_).2
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ => (sq_abs _).symm

theorem gradient_parts (x : X) :
    (∀ k, ‖classicalGradient (leafEntry h r k) x‖ ≤
      ‖classicalGradient (fun x : X => (setting h).temporalEntries (r,x)) x‖) ∧
    ‖classicalGradient (fun x : X => (setting h).temporalEntries (r,x)) x‖ ≤
      ∑ k, ‖classicalGradient (leafEntry h r k) x‖ :=
  root_sum (norm_nonneg _) (fun _ => norm_nonneg _)
    (gradient_sum (F := fun x : X => (setting h).temporalEntries (r,x)) (leafEntry_smooth h r) x)

theorem gradient_bound {p : ℝ≥0∞} (hp : 1 ≤ p) {b : ℝ}
    (hb : ∀ k, eLpNorm (classicalGradient (leafEntry h r k)) p volume ≤ ENNReal.ofReal b) :
    eLpNorm (classicalGradient fun x : X => (setting h).temporalEntries (r,x)) p volume ≤
      ENNReal.ofReal (6 * b) :=
  (array_sum hp (fun k => (entry_gradient h r k).aestronglyMeasurable)
    fun x => (gradient_parts h r x).2).trans (entries_sum hb)

/-- The frame derivatives of `A₀` from the coordinate derivatives of the entries. -/
theorem first_bound (hg : Metric (V.gram r)) {p : ℝ≥0∞} (hp : 1 ≤ p) {b : ℝ}
    (hb : ∀ k, eLpNorm (classicalGradient (leafEntry h r k)) p volume ≤ ENNReal.ofReal b) :
    eLpNorm (fun x : X => (setting h).derivArray (setting h).temporalEntries (r,x)) p volume ≤
      ENNReal.ofReal (12 * b) := by
  refine (array_sum hp (G := fun k => classicalD (frameMatrix E r) (leafEntry h r k))
    (fun k => (entry_frame h r k).continuous.aestronglyMeasurable) fun x => ?_).trans
      ((entries_sum (b := 2 * b) fun k => ?_).trans_eq (by ring_nf))
  · refine (root_sum (norm_nonneg _) (fun k => norm_nonneg _) ?_).2
    simp only [leafEntry_eq]
    exact first_sum h r x (temporal_eq h) (temporalEntry_smooth h)
  · exact (frame_first hg (frame_orthonormal h r) p).trans
      (mul_ofReal two_pos.le (ofNat_ofReal 2) (hb k))

/-- The second frame derivatives of `A₀`. -/
theorem second_bound (hg : Metric (V.gram r)) {b c : ℝ} (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c)
    (hc : eLpNorm (classicalGradient (frameMatrix E r)) 3 volume ≤ ENNReal.ofReal c)
    (h₁ : ∀ k, eLpNorm (classicalGradient (leafEntry h r k)) 3 volume ≤ ENNReal.ofReal b)
    (h₂ : ∀ k, eLpNorm (classicalGradient (classicalGradient (leafEntry h r k))) (3/2) volume ≤
      ENNReal.ofReal b) :
    eLpNorm (fun x : X => (setting h).derivArray ((setting h).derivArray
      (setting h).temporalEntries) (r,x)) (3/2) volume ≤ ENNReal.ofReal (12 * (b + c * b)) := by
  have hp : (1:ℝ≥0∞) ≤ 3/2 := (ENNReal.toReal_le_toReal (by simp) (by finiteness)).mp (by norm_num)
  refine (array_sum hp (G := fun k => classicalD (frameMatrix E r)
    (classicalD (frameMatrix E r) (leafEntry h r k)))
    (fun k => (Elliptic.ReferenceChart.classicalD_smooth (frame_smooth h r)
      (entry_frame h r k)).continuous.aestronglyMeasurable) fun x => ?_).trans
      ((entries_sum (b := 2 * b + 2 * (c * b)) fun k => ?_).trans_eq (by ring_nf))
  · refine (root_sum (norm_nonneg _) (fun k => norm_nonneg _) ?_).2
    simp only [leafEntry_eq]
    exact second_sum h r x (temporal_eq h) (temporalEntry_smooth h)
  · refine (frame_second hg (frame_smooth h r) (frame_orthonormal h r)
      (leafEntry_smooth h r k)).trans (add_ofReal (by positivity) (by positivity) ?_ ?_)
    · exact mul_ofReal two_pos.le (ofNat_ofReal 2) (h₂ k)
    · exact mul_ofReal two_pos.le (ofNat_ofReal 2) (mul_ofReal hc₀ hc (h₁ k))

end Entries

/-- The bounds on a leaf from which the temporal connection is estimated. -/
structure LeafBounds (K s : ℝ) : Prop where
  metric : Metric (V.gram r)
  small : Small (V.gram r)
  coulomb : (setting h).Coulomb
  one_le : 1 ≤ K
  nonneg : 0 ≤ s
  le_one : s ≤ 1
  space : ∀ p ∈ Icc (2:ℝ≥0∞) 6,
    eLpNorm (fun x : X => (setting h).spatialEntries (r,x)) p volume ≤ ENNReal.ofReal (K * s)
  accel : ∀ p ∈ Icc (2:ℝ≥0∞) 6,
    eLpNorm (fun x : X => accelEntries (setting h) (r,x)) p volume ≤ ENNReal.ofReal (K * s)
  deriv : eLpNorm (fun x : X => (setting h).derivArray (setting h).spatialEntries (r,x)) 2
    volume ≤ ENNReal.ofReal (K * s)
  curv : eLpNorm (fun x : X => curvEntries (setting h) (r,x)) 2 volume ≤ ENNReal.ofReal (K * s)
  frame : eLpNorm (classicalGradient (frameMatrix E r)) 3 volume ≤ ENNReal.ofReal (K * s)

variable {h r} {K s m : ℝ} (B : LeafBounds h r K s) (hm : 0 ≤ m)
  (h₆ : eLpNorm (fun x : X => (setting h).temporalEntries (r,x)) 6 volume ≤ ENNReal.ofReal m)
  (h₂ : eLpNorm (classicalGradient fun x : X => (setting h).temporalEntries (r,x)) 2 volume ≤
    ENNReal.ofReal m)
include B

namespace LeafBounds

theorem potential_size {p : ℝ≥0∞} (hp : p ∈ Icc (2:ℝ≥0∞) 6) :
    eLpNorm (fun x : X => ‖(setting h).spatialEntries (r,x)‖ + ‖accelEntries (setting h) (r,x)‖)
      p volume ≤ ENNReal.ofReal (2 * K * s) := by
  have hK := zero_le_one.trans B.one_le
  have hs := B.nonneg
  refine (eLpNorm_add_le ((smooth_spatial _).leaf r).norm.aestronglyMeasurable
    ((smooth_accel _).leaf r).norm.aestronglyMeasurable (one_le_two.trans hp.1)).trans ?_
  rw [eLpNorm_norm,eLpNorm_norm]
  exact (add_ofReal (by positivity) (by positivity) (B.space p hp) (B.accel p hp)).trans_eq
    (by ring_nf)

include hm h₆ in
theorem connection_size :
    eLpNorm (fun x : X => ‖(setting h).spatialEntries (r,x)‖ + ‖(setting h).temporalEntries (r,x)‖)
      6 volume ≤ ENNReal.ofReal (K * (s + m)) := by
  have hK := zero_le_one.trans B.one_le
  have hs := B.nonneg
  refine (eLpNorm_add_le ((smooth_spatial _).leaf r).norm.aestronglyMeasurable
    ((smooth_temporal _).leaf r).norm.aestronglyMeasurable (by norm_num)).trans ?_
  rw [eLpNorm_norm,eLpNorm_norm]
  refine (add_ofReal (by positivity) hm (B.space 6 ⟨by norm_num,le_rfl⟩) h₆).trans
    (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [B.one_le]

include h₂ in
theorem frame_size : eLpNorm (fun x : X => (setting h).derivArray (setting h).temporalEntries (r,x))
    2 volume ≤ ENNReal.ofReal (12 * m) :=
  first_bound h r B.metric one_le_two fun k =>
    (eLpNorm_mono fun x => (gradient_parts h r x).1 k).trans h₂

include hm h₆ h₂ in
/-- `‖TA‖₂ ≤ C (s + M)`. -/
theorem rate_size : eLpNorm (fun x : X => (setting h).timeArray (setting h).spatialEntries (r,x))
    2 volume ≤ ENNReal.ofReal (648 * K ^ 2 * (s + m)) := by
  have hK := zero_le_one.trans B.one_le
  have hs := B.nonneg
  have c₁ := ((smooth_temporal (setting h)).deriv (C := setting h)).leaf r
  have c₂ := (smooth_curv (setting h)).leaf r
  have c₃ := ((smooth_spatial (setting h)).leaf r).norm.add ((smooth_accel (setting h)).leaf r).norm
  have c₄ := ((smooth_spatial (setting h)).leaf r).norm.add
    ((smooth_temporal (setting h)).leaf r).norm
  have h₁ := (scalar_product exponents.1 c₃.aestronglyMeasurable c₄.aestronglyMeasurable).trans
    (mul_ofReal (by positivity) (B.potential_size ⟨by norm_num,by norm_num⟩)
      (B.connection_size hm h₆))
  have hc {F : X → ℝ} {c : ℝ} (hc : 0 ≤ c) :
      eLpNorm (fun x => c * F x) 2 volume ≤ ENNReal.ofReal c * eLpNorm F 2 volume := by
    have h := eLpNorm_const_smul c F 2 (volume : Measure X)
    rw [Real.enorm_eq_ofReal hc] at h
    exact h.le
  refine (eLpNorm_mono_real (g := fun x : X => 18 * (‖(setting h).derivArray
    (setting h).temporalEntries (r,x)‖ + ‖curvEntries (setting h) (r,x)‖ +
      12 * ((‖(setting h).spatialEntries (r,x)‖ + ‖accelEntries (setting h) (r,x)‖) *
        (‖(setting h).spatialEntries (r,x)‖ + ‖(setting h).temporalEntries (r,x)‖))))
    fun x => rate_le (setting h) (r,x)).trans ?_
  refine (hc (by norm_num)).trans ((mul_ofReal
    (y := 12 * m + K * s + 12 * (2 * K * s * (K * (s + m)))) (by norm_num) le_rfl ?_).trans
      (ENNReal.ofReal_le_ofReal ?_))
  · refine (eLpNorm_add_le (c₁.norm.add c₂.norm).aestronglyMeasurable
      ((c₃.mul c₄).const_mul 12).aestronglyMeasurable one_le_two).trans ?_
    refine add_ofReal (by positivity) (by positivity) ?_
      ((hc (by norm_num)).trans (mul_ofReal (by norm_num) le_rfl h₁))
    refine (eLpNorm_add_le c₁.norm.aestronglyMeasurable c₂.norm.aestronglyMeasurable
      one_le_two).trans ?_
    rw [eLpNorm_norm,eLpNorm_norm]
    exact add_ofReal (by positivity) (by positivity) (B.frame_size h₂) B.curv
  · have k₁ : K ≤ K ^ 2 := by nlinarith [B.one_le]
    have k₂ : 1 ≤ K ^ 2 := one_le_pow₀ B.one_le
    have k₃ : K * s ≤ K ^ 2 * s := mul_le_mul_of_nonneg_right k₁ hs
    have k₄ : m ≤ K ^ 2 * m := le_mul_of_one_le_left hm k₂
    have k₅ : s * (K ^ 2 * (s + m)) ≤ K ^ 2 * (s + m) :=
      mul_le_of_le_one_left (by positivity) B.le_one
    have k₆ : 2 * K * s * (K * (s + m)) = 2 * (s * (K ^ 2 * (s + m))) := by ring
    have k₇ : 0 ≤ K ^ 2 * s := by positivity
    rw [k₆]
    nlinarith

/-- The constant of the source. -/
def _root_.Curvature.Coulomb.Initial.TemporalBound.sourceCost (K : ℝ) : ℝ :=
  12960 * (1326 * K ^ 3)

include hm h₆ h₂ in
/-- The source in the three rows, `‖Δ_g A₀‖_p ≤ C s (s + M)`. -/
theorem source_size (k : Unit × Pair) {p : ℝ≥0∞} (hp : p = 6/5 ∨ p = 12/11 ∨ p = 3/2) :
    MemLp (fun x : X => (setting h).lap (fun q => (setting h).temporalEntries q k) (r,x)) p
      volume ∧
    eLpNorm (fun x : X => (setting h).lap (fun q => (setting h).temporalEntries q k) (r,x)) p
      volume ≤ ENNReal.ofReal (sourceCost K * (s * (s + m))) := by
  have hK := zero_le_one.trans B.one_le
  have hs := B.nonneg
  have c₁ := ((smooth_temporal (setting h)).deriv (C := setting h)).leaf r
  have c₂ := ((smooth_spatial (setting h)).deriv (C := setting h)).leaf r
  have c₅ := ((smooth_spatial (setting h)).time (C := setting h)).leaf r
  have c₃ := ((smooth_spatial (setting h)).leaf r).norm.add ((smooth_accel (setting h)).leaf r).norm
  have c₄ := ((smooth_spatial (setting h)).leaf r).norm.add
    ((smooth_temporal (setting h)).leaf r).norm
  have hy : eLpNorm (fun x : X => ‖(setting h).derivArray (setting h).spatialEntries (r,x)‖ +
      ‖(setting h).timeArray (setting h).spatialEntries (r,x)‖ +
      ‖(setting h).derivArray (setting h).temporalEntries (r,x)‖) 2 volume ≤
        ENNReal.ofReal (661 * K ^ 2 * (s + m)) := by
    refine (eLpNorm_add_le (c₂.norm.add c₅.norm).aestronglyMeasurable
      c₁.norm.aestronglyMeasurable one_le_two).trans ?_
    refine (add_le_add_left (eLpNorm_add_le c₂.norm.aestronglyMeasurable
      c₅.norm.aestronglyMeasurable one_le_two) _).trans ?_
    rw [eLpNorm_norm,eLpNorm_norm,eLpNorm_norm]
    refine (add_ofReal (by positivity) (by positivity) (add_ofReal (by positivity)
      (by positivity) B.deriv (B.rate_size hm h₆ h₂)) (B.frame_size h₂)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have k₁ : K ≤ K ^ 2 := by nlinarith [B.one_le]
    have k₂ : 1 ≤ K ^ 2 := one_le_pow₀ B.one_le
    have k₃ : K * s ≤ K ^ 2 * s := mul_le_mul_of_nonneg_right k₁ hs
    have k₄ : m ≤ K ^ 2 * m := le_mul_of_one_le_left hm k₂
    nlinarith
  have hr := source_row c₃.aestronglyMeasurable
    ((c₂.norm.add c₅.norm).add c₁.norm).aestronglyMeasurable c₄.aestronglyMeasurable
    (a := 2 * K * s) (by positivity) (by positivity) (by positivity)
    (fun p hp => B.potential_size hp) hy (B.connection_size hm h₆) hp
  have hb : eLpNorm (fun x : X => (setting h).lap (fun q => (setting h).temporalEntries q k)
      (r,x)) p volume ≤ ENNReal.ofReal (sourceCost K * (s * (s + m))) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 12960) (.of_forall fun x => ?_) p).trans
      ((mul_ofReal (by norm_num) le_rfl hr).trans (ENNReal.ofReal_le_ofReal ?_))
    · refine (source_entry (setting h) (r,x) V.vacuum B.coulomb k.2).trans ?_
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    · have k₁ : s * (s * (K ^ 3 * (s + m))) ≤ s * (K ^ 3 * (s + m)) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) B.le_one) hs
      unfold sourceCost
      nlinarith
  exact ⟨⟨(leafEntry_weak h r B.metric k).1.aestronglyMeasurable,
    hb.trans_lt ENNReal.ofReal_lt_top⟩,hb⟩

end LeafBounds

end Curvature.Coulomb.Initial.TemporalBound
