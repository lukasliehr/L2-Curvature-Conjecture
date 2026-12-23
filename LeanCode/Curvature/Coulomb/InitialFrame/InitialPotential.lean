import Curvature.Coulomb.InitialFrame.LeafArrays
import Curvature.Connection.Temporal.TwoTests
import Curvature.Elliptic.ScalarChart.Inverse

/-!
# The normalized curl potential at the initial cap

For step 2 of Proposition `st:preliminaries:reference-initial:bounds`. On a leaf whose metric is
close to the flat one, the compact test equations are the weak equations
`Δ_g (B_i)_{αβ} = -∑ ε_{ijl} e_j (A_l)_{αβ}` of the entries. The small chart inverse with the
exponents `(2,6)` bounds `‖D²u‖₂ + ‖Du‖₆` for each entry u by `‖dA‖₂`. The bounds of the frame
derivatives with the exponents `(3,6,2)` then give `‖dB‖₆` and `‖ddB‖₂`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open Bel (ChartSmooth)
open Connection (Setting)
open Connection.Temporal (VacuumChart SlabFrame mul_ofReal add_ofReal ofNat_ofReal)
open Connection.Temporal.VacuumChart (setting CurlTests)
open Elliptic.ReferenceChart (Pair Entries)
open Elliptic.ScalarChart (Metric Weak)
open Elliptic.ScalarChart.Inverse (Small C₀ C₀_pos)
open Harmonic (X)
open Initial.TemporalBound (frameMatrix SmoothArray smooth_spatial)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval (incl)
open Sobolev (classicalGradient)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {V : VacuumChart} {E : Fin 3 → Event → X} (h : SlabFrame V.space E) (r : V.J)

/-- The right side `∑ ε_{ijl} e_j (A_l)_{αβ}` of the potential equation on a leaf. -/
def curlSource (k : Fin 3 × Pair) (x : X) : ℝ := ∑ j, ∑ l, WeylArray.epsilon k.1 j l *
  (setting h).d (fun q => (setting h).spatialEntries q (l,k.2)) (r,x) j

theorem deriv_spatial_continuous :
    Continuous fun x : X => (setting h).derivArray (setting h).spatialEntries (r,x) :=
  (smooth_spatial (setting h)).deriv.leaf r

theorem curlSource_continuous (k : Fin 3 × Pair) : Continuous (curlSource h r k) := by
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
    continuous_const.mul ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 × (Fin 3 × Pair) => ℝ) (j,(l,k.2))).comp
    (deriv_spatial_continuous h r)

theorem curlSource_le (k : Fin 3 × Pair) (x : X) : ‖curlSource h r k x‖ ≤
    9 * ‖(setting h).derivArray (setting h).spatialEntries (r,x)‖ := by
  have ht (j l : Fin 3) : ‖WeylArray.epsilon k.1 j l *
      (setting h).d (fun q => (setting h).spatialEntries q (l,k.2)) (r,x) j‖ ≤
        ‖(setting h).derivArray (setting h).spatialEntries (r,x)‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Connection.Temporal.epsilon_abs _ _ _)).trans
      (PiLp.norm_apply_le ((setting h).derivArray (setting h).spatialEntries (r,x)) (j,(l,k.2)))
  refine (norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun l _ => ht j l).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem curlSource_norm (k : Fin 3 × Pair) : eLpNorm (curlSource h r k) 2 volume ≤
    9 * eLpNorm (fun x : X => (setting h).derivArray (setting h).spatialEntries (r,x)) 2
      volume := by
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (f := curlSource h r k)
    (g := fun x : X => (setting h).derivArray (setting h).spatialEntries (r,x)) (c := 9)
    (.of_forall (curlSource_le h r k)) 2
  rwa [ENNReal.ofReal_ofNat] at hb

variable {B : Event → Entries (Fin 3)}

theorem potential_entry (k : Fin 3 × Pair) :
    (fun q : V.J × X => (B ∘ incl) q k) = (fun z => B z k) ∘ incl := rfl

theorem potential_entry_smooth (hB : ChartSmooth V.space.slab B) (k : Fin 3 × Pair) :
    ChartSmooth V.space.slab fun z => B z k :=
  hB.map (PiLp.proj 2 (fun _ : Fin 3 × Pair => ℝ) k : Entries (Fin 3) →L[ℝ] ℝ).contDiff

/-- The compact tests give the weak equation of each entry. -/
theorem potential_weak (hB : ChartSmooth V.space.slab B) (hT : CurlTests h B)
    (k : Fin 3 × Pair) :
    Weak (V.gram r) (fun x : X => B (r,x) k) fun x => -curlSource h r k x := by
  have hu : ContDiff ℝ ∞ fun x : X => B (r,x) k :=
    entry_leaf_smooth r (potential_entry_smooth hB) k
  refine (Elliptic.ScalarChart.weak_tests_iff (Elliptic.ScalarChart.smooth_gradient hu)
    (curlSource_continuous h r k).neg.locallyIntegrable).mpr fun φ => ?_
  refine (hT r k.1 k.2 φ φ.contDiff φ.hasCompactSupport).trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change Elliptic.ScalarChart.ρ (V.gram r) x * curlSource h r k x * φ x =
    -(Elliptic.ScalarChart.ρ (V.gram r) x * -curlSource h r k x * φ x)
  ring

/-- The bounds of `‖D²u‖₂ + ‖Du‖₆` for the entries by the small chart inverse. -/
theorem potential_inverse (hg : Metric (V.gram r)) (hs : Small (V.gram r))
    (hB : ChartSmooth V.space.slab B) (hT : CurlTests h B) (k : Fin 3 × Pair)
    (h₆ : MemLp (fun x : X => B (r,x) k) 6 volume)
    (h₂ : MemLp (classicalGradient fun x : X => B (r,x) k) 2 volume) {b : ℝ}
    (hb : eLpNorm (fun x : X => (setting h).derivArray (setting h).spatialEntries (r,x)) 2 volume ≤
      ENNReal.ofReal b) :
    eLpNorm (classicalGradient (classicalGradient fun x : X => B (r,x) k)) 2 volume ≤
        ENNReal.ofReal (C₀ * (9 * b)) ∧
      eLpNorm (classicalGradient fun x : X => B (r,x) k) 6 volume ≤
        ENNReal.ofReal (C₀ * (9 * b)) := by
  have hf := (curlSource_norm h r k).trans (mul_ofReal (by norm_num) (ofNat_ofReal 9) hb)
  have hn : eLpNorm (fun x => -curlSource h r k x) 2 volume = eLpNorm (curlSource h r k) 2 volume :=
    eLpNorm_neg (curlSource h r k) 2 volume
  have he := Elliptic.ScalarChart.Inverse.estimate hg hs
    (entry_leaf_smooth r (potential_entry_smooth hB) k) h₆ h₂ (.inr ⟨rfl, rfl⟩)
    ⟨(curlSource_continuous h r k).neg.aestronglyMeasurable,
      (hn.trans_le hf).trans_lt ENNReal.ofReal_lt_top⟩ (potential_weak h r hB hT k)
  have hc := he.trans (mul_ofReal C₀_pos.le le_rfl (hn.trans_le hf))
  exact ⟨le_self_add.trans hc, le_add_self.trans hc⟩

/-- The number of the independent entries of `B`. -/
theorem sum_entries {q : Fin 3 × Pair → ℝ≥0∞} {b : ℝ} (hq : ∀ k, q k ≤ ENNReal.ofReal b) :
    ∑ k, q k ≤ ENNReal.ofReal (18 * b) := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hq k).trans_eq ?_
  rw [show (Finset.univ : Finset (Fin 3 × Pair)).card = 18 from by decide, nsmul_eq_mul,
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- `‖dB‖₆` and `‖ddB‖₂` in terms of `‖dA‖₂` and `‖De‖₃`. -/
theorem potential_derivatives (hg : Metric (V.gram r)) (hs : Small (V.gram r))
    (hB : ChartSmooth V.space.slab B) (hT : CurlTests h B)
    (hm : ∀ k, MemLp (fun x : X => B (r,x) k) 6 volume ∧
      MemLp (classicalGradient fun x : X => B (r,x) k) 2 volume) {b c : ℝ} (hb₀ : 0 ≤ b)
    (hc₀ : 0 ≤ c)
    (hb : eLpNorm (fun x : X => (setting h).derivArray (setting h).spatialEntries (r,x)) 2 volume ≤
      ENNReal.ofReal b)
    (hc : eLpNorm (classicalGradient (frameMatrix E r)) 3 volume ≤ ENNReal.ofReal c) :
    eLpNorm (fun x : X => (setting h).derivArray (B ∘ incl) (r,x)) 6 volume ≤
        ENNReal.ofReal (324 * (C₀ * b)) ∧
      eLpNorm (fun x : X => (setting h).derivArray ((setting h).derivArray (B ∘ incl)) (r,x)) 2
        volume ≤ ENNReal.ofReal (324 * ((1 + c) * (C₀ * b))) := by
  have hC := C₀_pos.le
  have hk (k) := potential_inverse h r hg hs hB hT k (hm k).1 (hm k).2 hb
  constructor
  · refine (array_first_sum h r hg (F := B ∘ incl) potential_entry (potential_entry_smooth hB)
      (p := 6) (by norm_num)).trans ((sum_entries (b := 2 * (C₀ * (9 * b))) fun k =>
        mul_ofReal two_pos.le (ofNat_ofReal 2) (hk k).2).trans_eq ?_)
    congr 1
    ring
  · refine (array_second h r hg (F := B ∘ incl) potential_entry
      (potential_entry_smooth hB)).trans ((sum_entries
        (b := 2 * (C₀ * (9 * b)) + 2 * (c * (C₀ * (9 * b)))) fun k => ?_).trans_eq ?_)
    · exact add_ofReal (by positivity) (by positivity)
        (mul_ofReal two_pos.le (ofNat_ofReal 2) (hk k).1)
        (mul_ofReal two_pos.le (ofNat_ofReal 2) (mul_ofReal hc₀ hc (hk k).2))
    · congr 1
      ring

end Curvature.Coulomb.InitialFrame
