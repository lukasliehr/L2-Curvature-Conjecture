import Curvature.LowReference.Bilinear.Contraction
import Curvature.LowReference.Bilinear.Pointwise
import Curvature.LowReference.Prefix.CurvatureCurrent
import Curvature.ProductSlab.Sources.MixedRules
import Curvature.Strategy.Provisional.Bounds

/-!
# The curvature work on a framed product with radial data

For `st:fd180-2:regional`. In the frame `k_{ij} = ∑_{a,l} ε_{ial} e_a B_{lj} + E_{ij}`, so the
contraction `∑ Q_{ij00} k_{ij}` is `|R|` times the sum of the contractions of `e_a B_{lj}` with the
Borel fields `V^a = ∑_i ε_{ial} Q_{ij00}/|R|`, up to the term with E. The null cancellation bounds
the normal parts of these fields by `|R(·,·,·,L)|`, so the flux bound (B2) and the coarea estimate
give the first claim of the lemma for a product with radial data.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse.Framed

open Bel (ChartPoint)
open Connection (sign)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Fields (tensorArray len_tensorArray len_continuousOn)
open Strategy (Pair)
open WeylArray (epsilon)

variable {s : ℝ} (B : Framed s) {z : ChartPoint}

/-- The pair `0j` of a boost entry. -/
def boost (j : Fin 3) : Pair := ⟨(0,j.succ),Fin.succ_pos j⟩

theorem boost_injective : Function.Injective boost := fun _ _ h =>
  Fin.succ_injective _ (congrArg (fun a : Pair => a.val.2) h)

theorem boost_entry_injective :
    Function.Injective fun p : Fin 3 × Fin 3 => ((p.1,boost p.2) : Fin 3 × Pair) := fun p q h => by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact Prod.ext h₁ (boost_injective h₂)

/-- The boost identity `k_{ij} = (A_i)_{0j}` in lowered entries. -/
theorem kk_boost (hz : z ∈ slab s) (i j : Fin 3) : B.kk i j z = B.pairs (i,boost j) z := by
  rw [B.kk_eq hz]
  change _ = sign 0 * B.A i.succ z 0 j.succ
  rw [show sign 0 = -1 from if_pos rfl,neg_one_mul]

/-- The difference `E = A - curl W` of the connection and the curl of an array. -/
def defect (W : Fin 3 × Pair → ChartPoint → ℝ) (a : Fin 3 × Pair) (z : ChartPoint) : ℝ :=
  B.pairs a z - curlArray (B.d W) a z

theorem defect_continuous {W : Fin 3 × Pair → ChartPoint → ℝ}
    (hW : ∀ a, ContDiffOn ℝ ∞ (W a) (slab s)) (a : Fin 3 × Pair) :
    ContinuousOn (B.defect W a) (slab s) :=
  (B.pairs_smooth a).continuousOn.sub (continuousOn_finsetSum _ fun j _ =>
    continuousOn_finsetSum _ fun l _ => continuousOn_const.mul
      (B.d_smooth hW (j,(l,a.2))).continuousOn)

/-- `k_{ij} = ∑_{a,l} ε_{ial} e_a W_{lj} + E_{ij}`. -/
theorem kk_split (W : Fin 3 × Pair → ChartPoint → ℝ) (hz : z ∈ slab s) (i j : Fin 3) :
    B.kk i j z = (∑ a, ∑ l, epsilon i a l * B.ds (W (l,boost j)) a z) +
      B.defect W (i,boost j) z := by
  rw [B.kk_boost hz]
  exact (add_sub_cancel (curlArray (B.d W) (i,boost j) z) (B.pairs (i,boost j) z)).symm

/-- The field `V^a = ∑_i ε_{ial} Q_{ij00}/|R|`, with the value zero at `R = 0`. -/
def workField (l j a : Fin 3) (z : ChartPoint) : ℝ :=
  (∑ i : Fin 3, epsilon i a l * B.belArray z i.succ j.succ 0 0) / len B.R z

theorem workField_borel (l j a : Fin 3) : Measurable ((slab s).restrict (B.workField l j a)) := by
  have h₁ : ContinuousOn (fun z => ∑ i : Fin 3, epsilon i a l * B.belArray z i.succ j.succ 0 0)
      (slab s) := continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul (B.belArray_smooth i.succ j.succ 0 0).continuousOn
  have h₂ : ContinuousOn (len B.R) (slab s) :=
    len_continuousOn fun i => (B.R_smooth i).continuousOn
  exact (continuousOn_iff_continuous_restrict.mp h₁).measurable.div
    (continuousOn_iff_continuous_restrict.mp h₂).measurable

section Vacuum

variable (hv : B.Vacuum) (hm : B.Maximal) (hz : z ∈ slab s)
include hv hm hz

/-- Multiplication back by `|R|`, also at `R = 0`. -/
theorem workField_mul (l j a : Fin 3) : len B.R z * B.workField l j a z =
    ∑ i : Fin 3, epsilon i a l * B.belArray z i.succ j.succ 0 0 := by
  by_cases h : len B.R z = 0
  · have h₀ (i : Fin 3) : B.belArray z i.succ j.succ 0 0 = 0 := by
      have h₁ := (entry_le_arrayNorm (fun a : Fin 3 × Fin 3 =>
        B.belArray z a.1.succ a.2.succ 0 0) (i,j)).trans (B.bel_pressure hv hm hz)
      rw [h,zero_pow two_ne_zero] at h₁
      exact abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _))
    simp only [h,h₀,mul_zero,zero_mul,Finset.sum_const_zero]
  · rw [workField,mul_div_cancel₀ _ h]

/-- The contraction `∑ Q_{ij00} k_{ij}` through the radial entries and the difference E. -/
theorem belSecond_split (W : Fin 3 × Pair → ChartPoint → ℝ) : B.belSecond z =
    len B.R z * (∑ p : Fin 3 × Fin 3, ∑ a,
      B.ds (W (p.1,boost p.2)) a z * B.workField p.1 p.2 a z) +
      ∑ p : Fin 3 × Fin 3, B.belArray z p.1.succ p.2.succ 0 0 * B.defect W (p.1,boost p.2) z := by
  have h (l j : Fin 3) : len B.R z * (∑ a, B.ds (W (l,boost j)) a z * B.workField l j a z) =
      ∑ a, ∑ i : Fin 3, B.belArray z i.succ j.succ 0 0 *
        (epsilon i a l * B.ds (W (l,boost j)) a z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm,B.workField_mul hv hm hz,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [belSecond]
  simp only [B.kk_split W hz,mul_add,Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine congrArg (· + _) ?_
  simp only [Finset.mul_sum] at h ⊢
  simp only [h]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The pointwise bound of the curvature work. -/
theorem belSecond_le (W : Fin 3 × Pair → ChartPoint → ℝ) : |B.belSecond z| ≤
    len B.R z * ((∑ p : Fin 3 × Fin 3, |∑ a,
      B.ds (W (p.1,boost p.2)) a z * B.workField p.1 p.2 a z|) +
        len (tensorArray B.R (B.defect W)) z) := by
  rw [B.belSecond_split hv hm hz W,mul_add,len_tensorArray,← mul_assoc,← sq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (len_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (len_nonneg _ _)
  · refine (ProductSlab.dot_le (fun p : Fin 3 × Fin 3 => B.belArray z p.1.succ p.2.succ 0 0)
      fun p => B.defect W (p.1,boost p.2) z).trans ?_
    refine mul_le_mul (B.bel_pressure hv hm hz) ?_ (arrayNorm_nonneg _) (sq_nonneg _)
    exact arrayNorm_injective boost_entry_injective fun a => B.defect W a z

end Vacuum

end Curvature.Optical.Lapse.Framed

namespace Curvature.Strategy.Provisional.Geometry

open Angular (Space Sphere)
open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Optical.Lapse (BorelArray slab)
open Optical.Lapse.Fields (tensorArray tensorArray_continuousOn)
open Optical.Lapse.Framed (boost boost_entry_injective len len_nonneg)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S d : ℝ} (G : Geometry S d) {m : ℝ}

theorem borel_dV {f : ChartPoint → ℝ} (hf : Measurable ((slab S).restrict f)) :
    AEMeasurable f G.dV :=
  (Optical.Lapse.Fields.slab_aemeasurable hf).mono_ac (withDensity_absolutelyContinuous _ _)

/-- (B2) bounds the normal part of the field `V` on every full face. -/
theorem work_face (hB : ∀ (σ : Sign) (θ : Sphere) (a : ℝ), ∀ r ∈ Ico 0 S,
      G.phases.flux σ θ a r ≤ ENNReal.ofReal m) (l j : Fin 3) (σ : Sign) (θ : Sphere) (v : ℝ) :
    eLpNorm (fun q => ∑ a, G.phases.unitEntry σ θ a (incl q) * G.workField l j a (incl q)) 2
      (G.phases.face σ θ v) ≤ ENNReal.ofReal m := by
  refine le_trans ?_ (hB σ θ v 0 ⟨le_rfl,G.length⟩)
  have hu : {q : G.times × Space | q.1.val ∈ Icc 0 S} = univ :=
    eq_univ_of_forall fun q => q.1.property
  rw [PhasePair.flux,hu,Measure.restrict_univ]
  refine eLpNorm_mono fun q => ?_
  have hz : incl q ∈ slab S := incl_mem_slab (B := G.toFramed) q
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (arrayNorm_nonneg _)]
  by_cases h₀ : len G.R (incl q) = 0
  · simp only [Optical.Lapse.Framed.workField,h₀,div_zero,mul_zero,Finset.sum_const_zero,abs_zero]
    exact arrayNorm_nonneg _
  · have hp : 0 < len G.R (incl q) := lt_of_le_of_ne (len_nonneg _ _) (Ne.symm h₀)
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_)
      (G.phases.bel_unit σ θ G.vacuum G.maximal hz l j)) hp
    refine (congrArg (· * _) (abs_of_pos hp).symm).trans ((abs_mul _ _).symm.trans ?_)
    refine congrArg abs ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => ?_))
    exact (mul_left_comm _ _ _).trans
      (congrArg (_ * ·) (G.workField_mul G.vacuum G.maximal hz l j a))

variable {W : Fin 3 × Pair → ChartPoint → ℝ} {Λ : ℝ}

/-- The absolute integral of the curvature work with radial data for the entries of W. -/
theorem work_bound (hW : ∀ a, ContDiffOn ℝ ∞ (W a) (slab S)) (X : ∀ a, G.RadialData (W a))
    (hc : G.toFields.Comparison Λ) (hb : ∀ σ θ, ∀ z ∈ slab S, G.phases.slope σ θ z ≤ 2)
    (hB : G.Bounds m) :
    ∫⁻ z, ‖G.belSecond z‖ₑ ∂G.dV ≤ ENNReal.ofReal √S * ENNReal.ofReal m *
      (ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal m * ENNReal.ofReal (∑ a, (X a).budget) +
        ENNReal.ofReal m * G.mixed 2 ⊤ (G.defect W)) := by
  have H := G.metricFamily
  let F (p : Fin 3 × Fin 3) (z : ChartPoint) : ℝ :=
    ∑ a, G.ds (W (p.1,boost p.2)) a z * G.workField p.1 p.2 a z
  let T := tensorArray G.R (G.defect W)
  have cR (i) : ContinuousOn (G.R i) (slab S) := (G.R_smooth i).continuousOn
  have cE (i) : ContinuousOn (G.defect W i) (slab S) := G.defect_continuous hW i
  have bR : BorelArray S G.R := .of_continuous cR
  have bT : BorelArray S T := .of_continuous (tensorArray_continuousOn cR cE)
  have mF (p) : AEMeasurable (F p) G.dV := G.borel_dV (Finset.measurable_fun_sum _ fun a _ =>
    ((continuousOn_iff_continuous_restrict.mp (G.ds_smooth (hW _) a).continuousOn).measurable.mul
      (G.workField_borel p.1 p.2 a)))
  have mR : AEMeasurable (len G.R) G.dV := G.borel_dV (Optical.Lapse.Fields.len_measurable bR)
  have mT : AEMeasurable (len T) G.dV := G.borel_dV (Optical.Lapse.Fields.len_measurable bT)
  -- Hölder with `|R|`
  have hh {f : ChartPoint → ℝ} (hf : AEMeasurable f G.dV) :
      ∫⁻ z, ‖len G.R z‖ₑ * ‖f z‖ₑ ∂G.dV ≤ G.bulk G.R * eLpNorm f 2 G.dV := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      hf.aestronglyMeasurable mR.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm] at h
    refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) h
    rw [Pi.smul_apply',smul_eq_mul,enorm_mul]
  have h₁ : G.bulk G.R ≤ ENNReal.ofReal √S * ENNReal.ofReal m :=
    (hc.bulk_bounds bR).1.trans ((Optical.Lapse.Fields.mixed_two_le 2 G.R).trans
      (mul_le_mul_right hB.b1 _))
  have h₂ (p : Fin 3 × Fin 3) : eLpNorm (F p) 2 G.dV ≤ ENNReal.ofReal (4 * Real.pi) *
      ENNReal.ofReal m * ENNReal.ofReal (X (p.1,boost p.2)).budget :=
    G.framed_coarea (hW _) (X _) (G.workField_borel p.1 p.2) hb (G.work_face hB.b2 p.1 p.2)
  have h₃ : G.bulk T ≤ ENNReal.ofReal m * G.mixed 2 ⊤ (G.defect W) := by
    refine (hc.bulk_bounds bT).1.trans ((H.mixed_tensor (h₁ := ⊤) (h₂ := 2) (z₁ := 2) (z₂ := ⊤)
      cR cE (by simp) (by simp) ENNReal.top_ne_zero two_ne_zero).trans ?_)
    exact mul_le_mul_left hB.b1 _
  have h₄ : ∑ p : Fin 3 × Fin 3, ENNReal.ofReal (X (p.1,boost p.2)).budget ≤
      ENNReal.ofReal (∑ a, (X a).budget) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => (X a).budget_nonneg]
    exact (Finset.sum_map Finset.univ ⟨_,boost_entry_injective⟩
      fun a => ENNReal.ofReal (X a).budget).symm.trans_le
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  calc ∫⁻ z, ‖G.belSecond z‖ₑ ∂G.dV
      ≤ ∫⁻ z, (∑ p, ‖len G.R z‖ₑ * ‖F p z‖ₑ) + ‖len G.R z‖ₑ * ‖len T z‖ₑ ∂G.dV := by
        refine lintegral_mono_ae ?_
        filter_upwards [G.ae_mem_slab] with z hz
        have h := G.belSecond_le G.vacuum G.maximal hz W
        rw [← Finset.mul_sum,← mul_add,← ofReal_norm (G.belSecond z)]
        refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (len_nonneg _ _),ENNReal.ofReal_add
          (Finset.sum_nonneg fun p _ => abs_nonneg _) (len_nonneg _ _),
          ENNReal.ofReal_sum_of_nonneg fun p _ => abs_nonneg _,
          Real.enorm_of_nonneg (len_nonneg G.R z),Real.enorm_of_nonneg (len_nonneg T z)]
        refine congrArg (fun c => _ * (c + _)) (Finset.sum_congr rfl fun p _ => ?_)
        exact (Real.enorm_eq_ofReal_abs _).symm
    _ = (∑ p, ∫⁻ z, ‖len G.R z‖ₑ * ‖F p z‖ₑ ∂G.dV) +
          ∫⁻ z, ‖len G.R z‖ₑ * ‖len T z‖ₑ ∂G.dV := by
        have h₅ : AEMeasurable (fun z => ‖len G.R z‖ₑ * ‖len T z‖ₑ) G.dV := mR.enorm.mul mT.enorm
        have h₆ (p) : AEMeasurable (fun z => ‖len G.R z‖ₑ * ‖F p z‖ₑ) G.dV :=
          mR.enorm.mul (mF p).enorm
        rw [lintegral_add_right' _ h₅,lintegral_finsetSum' _ fun p _ => h₆ p]
    _ ≤ (∑ p, G.bulk G.R * eLpNorm (F p) 2 G.dV) + G.bulk G.R * G.bulk T :=
        add_le_add (Finset.sum_le_sum fun p _ => hh (mF p)) (hh mT)
    _ = G.bulk G.R * ((∑ p, eLpNorm (F p) 2 G.dV) + G.bulk T) := by
        rw [mul_add,Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul' h₁ (add_le_add ?_ h₃)
        refine (Finset.sum_le_sum fun p _ => h₂ p).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_right h₄ _

end Curvature.Strategy.Provisional.Geometry
