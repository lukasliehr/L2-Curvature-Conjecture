import Curvature.ProductSlab.Sources.Arrays
import Curvature.ProductSlab.Sources.Mixed
import Curvature.Strategy.Framed.Estimates.Low
import Curvature.Strategy.Framed.Estimates.Charts

/-!
# Reference data for the temporal connection

Definition `st:fd158-1:reference-data`. The datum is a smooth maximal vacuum Coulomb product with
the limit of the lapse, the energy path of `1 - n`, the initial and time integrated bounds of the
metric and the norms of the curvature and the connection arrays at the size `m = Mε`. The dyadic
radius `R_* = 2^j` of the text carries no condition, so the same structure is used for every `j`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open Framed (len len_nonneg)
open Strategy (Pair)

variable {s : ℝ}

namespace Fields

/-- The measure `dt dμ_t` in the product labels, `dt ⊗ dx` with the density `√det g`. -/
def labels (B : Fields s) : Measure ChartPoint :=
  ((volume.restrict (Ioo 0 s)).prod (volume : Measure ChartSpace)).withDensity
    fun z => ENNReal.ofReal (B.density z)

/-- The measure in the labels is integrated leaf by leaf. -/
theorem MetricFamily.labels_integral {B : Fields s} (H : B.MetricFamily) {F : ChartPoint → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z ∂B.labels = ∫⁻ t in Ioo 0 s, ∫⁻ x, F (t,x) ∂B.leaf t := by
  have hm : MeasurableSet (Ioo 0 s ×ˢ (univ : Set ChartSpace)) := measurableSet_Ioo.prod .univ
  have hμ : (volume.restrict (Ioo 0 s)).prod (volume : Measure ChartSpace) =
      (volume : Measure ChartPoint).restrict (Ioo 0 s ×ˢ univ) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  have hd : AEMeasurable (fun z => ENNReal.ofReal (B.density z))
      ((volume.restrict (Ioo 0 s)).prod (volume : Measure ChartSpace)) := by
    rw [hμ]
    exact ((H.density_continuous.mono (prod_mono Ioo_subset_Icc_self le_rfl)).aemeasurable
      hm).ennreal_ofReal
  rw [labels,lintegral_withDensity_eq_lintegral_mul₀ hd hF.aemeasurable,
    lintegral_prod _ (hd.mul hF.aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht' : t ∈ Icc 0 s := Ioo_subset_Icc_self ht
  have hc : Continuous fun x : ChartSpace => B.density (t,x) :=
    H.density_continuous.comp_continuous (f := fun x : ChartSpace => ((t,x) : ChartPoint))
      (by fun_prop) fun x => ⟨ht',mem_univ _⟩
  exact (lintegral_withDensity_eq_lintegral_mul _ hc.measurable.ennreal_ofReal
    (hF.comp measurable_prodMk_left)).symm

end Fields

namespace Framed

/-- The metrics of the leaves of a framed product form a smooth family. -/
theorem metricFamily (B : Framed s) : B.MetricFamily := ⟨B.length,B.smooth_g,B.symmetric,B.positive⟩

theorem leafNorm_leafSize (B : Framed s) {ι : Type*} [Fintype ι] (t : ℝ) (z : ℝ≥0∞)
    (U : ι → ChartPoint → ℝ) : B.leafNorm t z U = B.leafSize t z U := rfl

end Framed

/-- **Definition** `st:fd158-1:reference-data`. A datum for the parameters `K₀`, `M`, `ε` and
`d = d_*` on `[0,s] × ℝ³`. The size is `m = Mε`. The time interval, the metric, the frame and the
Coulomb condition are the fields of `LocalProduct`. -/
structure ReferenceData (K₀ s M ε d : ℝ) extends LocalProduct s where
  one_le_M : 1 ≤ M
  eps : ε ∈ Ioc (0:ℝ) 1
  nonneg : 0 ≤ d
  limit : ∀ t ∈ Icc 0 s, Tendsto (fun x => n (t,x)) (cocompact ChartSpace) (𝓝 1)
  path : toFramed.EnergyPath
  initial : toFramed.initialError ≤ ENNReal.ofReal (K₀*ε)
  time_integral : toFramed.distortion ≤ ENNReal.ofReal d
  curvature : toFramed.mixed ⊤ 2 toFramed.R ≤ ENNReal.ofReal (M*ε)
  spatial : toFramed.mixed ⊤ 2 toFramed.pairs + toFramed.mixed ⊤ 2 (toFramed.full toFramed.pairs) ≤
    ENNReal.ofReal (M*ε)
  seven : toFramed.mixed 2 7 toFramed.pairs ≤ ENNReal.ofReal (M*(M*ε))
  temporal : toFramed.mixed ⊤ 4 toFramed.pairs₀ + toFramed.mixed ⊤ 2 (toFramed.d toFramed.pairs₀) +
    toFramed.mixed 2 pE toFramed.Y + toFramed.mixed 2 sE (toFramed.d toFramed.Y) ≤
      ENNReal.ofReal (M*ε)

namespace ReferenceData

variable {K₀ M ε d : ℝ} (D : ReferenceData K₀ s M ε d)
include D

theorem size_pos : 0 < M*ε := mul_pos (zero_lt_one.trans_le D.one_le_M) D.eps.1

theorem eps_le : ε ≤ M*ε := le_mul_of_one_le_left D.eps.1.le D.one_le_M

omit D in
/-- The spatial derivatives are entries of the full frame derivative, with the time derivative in
the remaining entries. -/
theorem full_square {ι : Type*} [Fintype ι] (B : Framed s) (U : ι → ChartPoint → ℝ)
    {z : ChartPoint} (hz : z ∈ slab s) :
    len (B.full U) z ^ 2 = len (B.d U) z ^ 2 + len (B.dt U) z ^ 2 := by
  simp only [len,DivCurl.arrayNorm_sq,Fintype.sum_prod_type,Fin.sum_univ_succ (n := 3)]
  rw [add_comm]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  change fderivWithin ℝ (U i) (slab s) z (B.e 0 z) ^ 2 = _
  rw [B.e_zero hz]
  rfl

theorem d_pairs_le : D.mixed ⊤ 2 (D.d D.pairs) ≤ D.mixed ⊤ 2 (D.full D.pairs) :=
  Fields.mixed_mono fun z hz => by
    refine (sq_le_sq₀ (len_nonneg _ _) (len_nonneg _ _)).mp ?_
    rw [full_square D.toFramed D.pairs hz]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem dt_pairs_le : D.mixed ⊤ 2 (D.dt D.pairs) ≤ D.mixed ⊤ 2 (D.full D.pairs) :=
  Fields.mixed_mono fun z hz => by
    refine (sq_le_sq₀ (len_nonneg _ _) (len_nonneg _ _)).mp ?_
    rw [full_square D.toFramed D.pairs hz]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- The datum is a normal datum of size `m = Mε`. -/
def toNormalData : NormalData s (M*ε) where
  toFramed := D.toFramed
  time := D.time
  size := D.size_pos
  vacuum := D.vacuum
  maximal := D.maximal
  coulomb := D.coulomb
  curvature := D.curvature
  spatial := (add_le_add le_rfl D.d_pairs_le).trans D.spatial
  temporal := (le_self_add.trans le_self_add).trans D.temporal

/-- The single norms of the datum. -/
theorem parts : D.mixed ⊤ 2 D.pairs ≤ ENNReal.ofReal (M*ε) ∧
    D.mixed ⊤ 2 (D.full D.pairs) ≤ ENNReal.ofReal (M*ε) ∧
    D.mixed ⊤ 4 D.pairs₀ ≤ ENNReal.ofReal (M*ε) ∧
    D.mixed ⊤ 2 (D.d D.pairs₀) ≤ ENNReal.ofReal (M*ε) ∧
    D.mixed 2 pE D.Y + D.mixed 2 sE (D.d D.Y) ≤ ENNReal.ofReal (M*ε) := by
  have h := D.temporal
  refine ⟨le_self_add.trans D.spatial,le_add_self.trans D.spatial,?_,?_,?_⟩
  · exact (le_self_add.trans (le_self_add.trans le_self_add)).trans h
  · exact (le_add_self.trans (le_self_add.trans le_self_add)).trans h
  · rw [add_assoc] at h
    exact le_add_self.trans h

end ReferenceData

end Curvature.Optical.Lapse
