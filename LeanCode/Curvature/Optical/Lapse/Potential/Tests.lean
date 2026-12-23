import Curvature.Connection.Temporal.TwoTests
import Curvature.LowReference.Arrays
import Curvature.LowReference.LeafMeasure
import Curvature.Optical.Lapse.Potential.Spatial
import Curvature.Recovery.LapseStep.Energy

/-!
# The two tests of the potential in the frame of the datum

For `st:a20-reference-potential:low`. The slab of a potential datum with its adapted Coulomb frame
is a normal product. The independent lowered arrays and their derivatives `T` and `d` on this
product are the arrays of the datum, the leaf volume is `ρ dx`, and the weak equation of each entry
is the compact test equation of the two-test lemma.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Matrix Matrix.Norms.Frobenius Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection.Temporal (NormalProduct entries_form leaf_smooth)
open DivCurl (arrayNorm arrayNorm_eq)
open Framed (len len_continuous len_nonneg slice_smooth)
open Harmonic (X volumeMeasure)
open LowReference (arrayField)
open NormalizedPhase.Interval
open Sobolev (axis classicalGradient)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

namespace Framed

variable {s : ℝ} {B : Framed s} {hm : B.Maximal} {ι : Type*} {U : ι → ChartPoint → ℝ}

theorem arrayField_norm [Fintype ι] (z : ChartPoint) : ‖arrayField U z‖ = len U z :=
  (arrayNorm_eq fun i => U i z).symm

theorem setting_timeArray (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (q : B.times × X) :
    (setting hm).timeArray (arrayField U ∘ incl) q = arrayField (B.dt U) (incl q) :=
  congrArg (WithLp.toLp 2) (funext fun i => setting_dT q (hU i))

theorem setting_derivArray (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (q : B.times × X) :
    (setting hm).derivArray (arrayField U ∘ incl) q = arrayField (B.d U) (incl q) :=
  congrArg (WithLp.toLp 2) (funext fun k => setting_ds q (hU k.2) k.1)

theorem setting_spatialEntries (q : B.times × X) :
    (setting hm).spatialEntries q = arrayField B.pairs (incl q) :=
  congrArg (WithLp.toLp 2) (funext fun k => setting_conn k.1.succ k.2.val.1 k.2.val.2 q)

theorem setting_temporalEntries (q : B.times × X) : (setting hm).temporalEntries q =
    arrayField (fun k : Unit × Pair => B.pairs₀ k.2) (incl q) :=
  congrArg (WithLp.toLp 2) (funext fun k => setting_conn 0 k.2.val.1 k.2.val.2 q)

theorem temporal_unit (z : ChartPoint) :
    len (fun k : Unit × Pair => B.pairs₀ k.2) z = len B.pairs₀ z :=
  congrArg Real.sqrt (by rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton])

end Framed

namespace PotentialData

variable {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m) {t : ℝ} (ht : t ∈ Icc 0 S)
  {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}

/-- The slab with the adapted Coulomb frame as a normal product. -/
abbrev normalProduct : NormalProduct D.jet.setting 0 S := D.jet.normal

theorem leaf_point (x : X) : incl (D.normalProduct.leafMap ht x) = (t,x) :=
  D.normalProduct.chart.map_slice _ x

theorem leaf_gram (y : ChartPoint) (i j : Fin 3) :
    D.normalProduct.chart.gram y i j = D.g y (axis i) (axis j) := rfl

/-- The volume `ρ dx` of the product is the volume of the leaf. -/
theorem leaf_volume_eq :
    Elliptic.ReferenceChart.leafMeasure (fun y => D.normalProduct.chart.gram (t,y)) =
      D.leaf t := rfl

theorem leafNorm_array {p : ℝ≥0∞} {F : X → EuclideanSpace ℝ ι}
    (hF : ∀ x, F x = arrayField U (t,x)) :
    Elliptic.ReferenceChart.leafNorm (fun y => D.normalProduct.chart.gram (t,y)) p F =
      D.leafNorm t p U := by
  rw [Elliptic.ReferenceChart.leafNorm, D.leaf_volume_eq]
  refine (eLpNorm_norm F).symm.trans (congrArg (eLpNorm · p (D.leaf t)) (funext fun x => ?_))
  rw [hF x]
  exact Framed.arrayField_norm (t,x)

include D in
theorem smooth_array (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S)) :
    Bel.ChartSmooth (slab S) (arrayField U) := by
  refine (LowReference.smooth_iff D.length).mpr ?_
  exact (contDiffOn_piLp 2).mpr hU

omit [Fintype ι] in
theorem time_array (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S)) :
    D.jet.setting.timeArray (arrayField U ∘ D.normalProduct.chart.map) =
      arrayField (D.dt U) ∘ D.normalProduct.chart.map :=
  funext fun q => Framed.setting_timeArray (hm := D.maximal) hU q

omit [Fintype ι] in
theorem deriv_array (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S)) :
    D.jet.setting.derivArray (arrayField U ∘ D.normalProduct.chart.map) =
      arrayField (D.d U) ∘ D.normalProduct.chart.map :=
  funext fun q => Framed.setting_derivArray (hm := D.maximal) hU q

/-- The five norms of the two-test lemma are the leaf norms of the datum. -/
theorem potentialNorms_eq : D.normalProduct.potentialNorms (arrayField D.potentials) ht =
    D.leafNorm t 6 D.potentials + D.leafNorm t 6 (D.dt D.potentials) +
      D.leafNorm t 2 (D.d D.potentials) + D.leafNorm t 2 (D.d (D.dt D.potentials)) +
        D.leafNorm t 2 (D.dt (D.d D.potentials)) := by
  have hU := D.potentials_smooth
  have hT := D.timeArray_smooth hU
  have hd := D.d_smooth hU
  have hp (x : X) := D.leaf_point ht x
  rw [NormalProduct.potentialNorms, D.time_array hU, D.deriv_array hU, D.deriv_array hT,
    D.time_array hd]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
    ?_) ?_
  · exact D.leafNorm_array fun x => rfl
  all_goals exact D.leafNorm_array fun x => congrArg _ (hp x)

/-- The weak equation of each independent entry is the compact test equation. -/
theorem curl_tests : D.normalProduct.CurlTests (arrayField D.potentials) := by
  intro t ht i ab v hv hc
  obtain ⟨w, hw, he⟩ :=
    (LowReference.leafPoisson_iff D.toFramed ht).mp (D.poisson ht i ab.val.1 ab.val.2)
  have hg := Recovery.LapseStep.gradient_of_smooth (slice_smooth (D.smooth_B i _ _) ht) hw
  refine Eq.trans (integral_congr_ae ?_) ((he ⟨v, hv, hc, subset_univ _⟩).trans
    (integral_congr_ae (.of_forall fun x => ?_)))
  · filter_upwards [hg] with x hx
    rw [Elliptic.QuotientEnergy.act, hx]
    rfl
  · refine congrArg (· * v x) (congrArg (D.density (t,x) * ·) ?_)
    change (∑ j, ∑ l : Fin 3, WeylArray.epsilon i j l *
      D.ds (D.conn l.succ ab.val.1 ab.val.2) j (t,x)) = _
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      congrArg (WeylArray.epsilon i j l * ·) ?_
    have h₁ : (fun q => D.jet.setting.spatialEntries q (l,ab)) =
        D.conn l.succ ab.val.1 ab.val.2 ∘ incl :=
      funext fun q => Framed.setting_conn (hm := D.maximal) l.succ ab.val.1 ab.val.2 q
    rw [h₁]
    exact (congrArg (D.ds (D.conn l.succ ab.val.1 ab.val.2) j) (D.leaf_point ht x)).symm.trans
      (Framed.setting_ds (hm := D.maximal) (D.normalProduct.leafMap ht x)
        (D.conn_smooth l.succ ab.val.1 ab.val.2) j).symm

include ht in
/-- The leaf metric is between one half and two in the given labels. -/
theorem leaf_metric : D.normalProduct.chart.LeafMetric t where
  smooth := leaf_smooth D.normalProduct.chart.gram_smooth fun y => ⟨ht, mem_univ y⟩
  symmetric x := Matrix.IsSymm.ext fun i j => D.symmetric (t,x) ⟨ht, mem_univ x⟩ _ _
  bounds x v := by
    have h := (D.flux ht).1 x v
    rw [show v.ofLp ⬝ᵥ D.normalProduct.chart.gram (t,x) *ᵥ v.ofLp = D.g (t,x) v v from
      (entries_form _ v v).symm]
    exact ⟨by rw [one_div]; exact h.1, h.2⟩

end PotentialData
end Curvature.Optical.Lapse
