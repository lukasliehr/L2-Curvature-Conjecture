import Curvature.Connection.Temporal.ChartOperator
import Curvature.Connection.Temporal.SlabFrame
import Curvature.Coulomb.Window.DensityPaths
import Curvature.LowReference.JetData
import Curvature.LowReference.MeasureChange
import Curvature.Strategy.NormalGraph.CollarArrays

/-!
# The spatial measure and time norms

Lemma `st:fd180-8:measure`. The slab with its adapted frame is a normal product, so the maximality
of the leaves gives a volume density which does not depend on time. By the comparison of the
metric with the Euclidean one, the volume of each leaf and `dx` are bounded by `Λ^{3/2}` times each
other. The identity on classes is therefore an equivalence of the spaces `L^p` and `H^m`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference

open Bel (ChartPoint)
open Connection.Temporal (NormalProduct ProductChart inclusion_etale inclusion_range)
open Coulomb.Window (W densityMeasure)
open Harmonic (X)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (incl_slab)
open Optical.NormalizedPhase.Interval
open Sobolev (axis)
open Strategy.NormalGraph (metricArray metricArray_matrix)
open Weighted (JetIndex)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ}

/-- The inclusion of the slab is a product chart of the connection setting. -/
def slabChart {B : Framed S} (hm : B.Maximal) : ProductChart (Framed.setting hm) (slab S) where
  map := incl
  etale := inclusion_etale
  embedding := incl_embedding
  range_eq := inclusion_range
  unique := B.unique
  clock _ := rfl
  n := B.n
  h := B.g
  frame i z := (B.e i.succ z).2
  smooth_n := B.smooth_n
  smooth_h := B.smooth_g
  smooth_frame i := (B.smooth_e i.succ).map (ContinuousLinearMap.snd ℝ ℝ X).contDiff
  n_pos := B.n_pos
  h_symm hz := B.symmetric _ hz
  h_pos := B.positive
  metric _ u v := SlabMetric.field_apply u v
  frame_eq i q := (Framed.dι_e q i.succ).trans (Prod.ext (B.spatial_time (incl_slab q) i) rfl)

namespace JetData

variable {Λ : ℝ} (D : JetData S Λ)

/-- The data form a vacuum normal product with a Coulomb frame on `[0,S]`. -/
def normal : NormalProduct D.setting 0 S where
  le := D.length.le
  Ω := slab S
  domain := .inl ⟨D.length, rfl⟩
  chart := slabChart D.maximal
  vacuum := D.setting_vacuum
  coulomb := D.setting_coulomb

/-- The density `ρ₀ = √det g(0,·)`. -/
def initialDensity (x : X) : ℝ := √(metricArray D.toFramed 0 x).det

theorem density_eq {t : ℝ} (ht : t ∈ Icc 0 S) (x : X) : D.density (t,x) = D.initialDensity x :=
  D.normal.density_constant ht (left_mem_Icc.mpr D.length.le) x

/-- The volume of every leaf is `ρ₀ dx`. -/
theorem leaf_measure {t : ℝ} (ht : t ∈ Icc 0 S) : D.leaf t = densityMeasure D.initialDensity :=
  congrArg (volume.withDensity ·) (funext fun x => congrArg ENNReal.ofReal (D.density_eq ht x))

/-- The bounds `Λ^{-3/2} ≤ ρ₀ ≤ Λ^{3/2}`. -/
theorem density_bounds (x : X) :
    Λ ^ (-(3 / 2 : ℝ)) ≤ D.initialDensity x ∧ D.initialDensity x ≤ Λ ^ (3 / 2 : ℝ) := by
  have h₀ : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.length.le
  have h := MetricWeights.matrix_bounds (D.leaf_riemannian h₀) D.one (D.leaf_comparable h₀) x
  rw [MetricWeights.weight, ← metricArray_matrix] at h
  rw [show (-(3 / 2 : ℝ)) = -(3:ℝ)/2 by ring]
  exact ⟨h.1, h.2.1⟩

/-- Each of the measures `dx` and `dμ_t` is at most `Λ^{3/2}` times the other one. -/
theorem comparable {t : ℝ} (ht : t ∈ Icc 0 S) :
    MeasureComparable (ENNReal.ofReal (Λ ^ (3 / 2 : ℝ))) (volume : Measure X) (D.leaf t) := by
  have hΛ : 0 < Λ := zero_lt_one.trans_le D.one
  have hp : 0 < Λ ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hΛ _
  rw [D.leaf_measure ht]
  refine ⟨ENNReal.ofReal_ne_top,
    Coulomb.Window.densityMeasure_le fun x => (D.density_bounds x).2, ?_⟩
  have h := Coulomb.Window.densityMeasure_ge fun x => (D.density_bounds x).1
  calc (volume : Measure X) = ENNReal.ofReal (Λ ^ (3 / 2 : ℝ)) •
        ENNReal.ofReal (Λ ^ (-(3 / 2 : ℝ))) • (volume : Measure X) := by
        rw [smul_smul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hΛ.le _), ← Real.rpow_add hΛ,
          add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_smul]
    _ ≤ _ := by gcongr

variable {t : ℝ} {V : Type*} [NormedAddCommGroup V]

theorem leaf_ae (ht : t ∈ Icc 0 S) : ae (D.leaf t) = ae (volume : Measure X) :=
  (D.comparable ht).ae_eq

include D in
private theorem constant_power (q : ℝ) :
    (ENNReal.ofReal (Λ ^ (3 / 2 : ℝ))).toReal ^ q = Λ ^ (3 / 2 * q) := by
  have hΛ : 0 < Λ := zero_lt_one.trans_le D.one
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hΛ.le _), ← Real.rpow_mul hΛ.le]

include D in
private theorem lower_bound {q a b : ℝ} (h : a ≤ Λ ^ q * b) : Λ ^ (-q) * a ≤ b := by
  have hΛ : 0 < Λ := zero_lt_one.trans_le D.one
  rwa [Real.rpow_neg hΛ.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hΛ _)]

/-- The identity on classes between `L^p(dx)` and `L^p(dμ_t)` has the bounds `Λ^{±3/(2p)}`, with
the exponent zero for `p = ∞`. -/
theorem lebesgue_equivalent (ht : t ∈ Icc 0 S) [NormedSpace ℝ V] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : Lp V p (volume : Measure X)) :
    ⇑((D.comparable ht).lebesgue V p z) =ᵐ[volume] ⇑z ∧
      Λ ^ (-(3 / 2 * (1 / p).toReal)) * ‖z‖ ≤ ‖(D.comparable ht).lebesgue V p z‖ ∧
      ‖(D.comparable ht).lebesgue V p z‖ ≤ Λ ^ (3 / 2 * (1 / p).toReal) * ‖z‖ := by
  have h := (D.comparable ht).lebesgue_norm z
  rw [D.constant_power] at h
  exact ⟨((D.comparable ht).lebesgue_ae z).filter_mono (D.leaf_ae ht).ge, D.lower_bound h.2, h.1⟩

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The identity on classes between `H^m(dx)` and `H^m(dμ_t)`, with the same Cartesian weak
derivatives, has the bounds `Λ^{±3/4}` for the square sum norms. -/
theorem sobolev_equivalent (ht : t ∈ Icc 0 S) (m : ℕ) (z : W m V) :
    (∀ α : JetIndex m,
        ⇑(((D.comparable ht).sobolev m V z).val α) =ᵐ[volume] ⇑(W.read α z)) ∧
      Λ ^ (-(3 / 4 : ℝ)) * ‖z‖ ≤ ‖(D.comparable ht).sobolev m V z‖ ∧
      ‖(D.comparable ht).sobolev m V z‖ ≤ Λ ^ (3 / 4 : ℝ) * ‖z‖ := by
  have h := (D.comparable ht).sobolev_norm z
  have hc := D.constant_power (1 / 2)
  rw [show (3 / 2 * (1 / 2) : ℝ) = 3 / 4 by norm_num] at hc
  rw [hc] at h
  exact ⟨(D.comparable ht).sobolev_ae z, D.lower_bound h.2, h.1⟩

end JetData

end Curvature.LowReference
