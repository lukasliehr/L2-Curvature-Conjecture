import Curvature.LowReference.Bilinear.Lines
import Curvature.LowReference.Bilinear.Regional
import Curvature.Strategy.Schematic

/-!
# The normal distortion of a framed product with radial data

For `st:fd180-2:regional`. In the frame `|k| ≤ ∑_{i,j,l} |∑_a ε_{ial} e_a B_{lj}| + |E|`. The line
estimates of the entries bound the first term for almost every label. The difference E is
continuous, so its length at every point is at most its supremum over the leaf, and the
Cauchy--Schwarz inequality in time bounds its line integral. Fatou's lemma gives the bound at every
label.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.Geometry

open Angular (Space)
open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Optical.Lapse (arrayNorm_injective slab)
open Optical.Lapse.Framed (boost boost_entry_injective len len_nonneg)
open WeylArray (epsilon)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S d s : ℝ} (G : Geometry S d)

/-- A bound of the line integrals of a nonnegative continuous field for almost every label holds
for every label. -/
theorem line_dense {f : ChartPoint → ℝ} (hf : ContinuousOn f (slab S)) (hs : s ∈ Icc 0 S)
    {C : ℝ≥0∞} (h : ∀ᵐ x ∂(volume : Measure Space),
      ∫⁻ t in Icc 0 s, ENNReal.ofReal (f (t,x)) ≤ C) (x : Space) :
    ∫⁻ t in Icc 0 s, ENNReal.ofReal (f (t,x)) ≤ C := by
  obtain ⟨y,hy,hl⟩ := mem_closure_iff_seq_limit.mp (Measure.dense_of_ae h x)
  have hI {t : ℝ} (ht : t ∈ Icc 0 s) : t ∈ Icc 0 S := ⟨ht.1,ht.2.trans hs.2⟩
  have hc (x : Space) : ContinuousOn (fun t => f (t,x)) (Icc 0 s) :=
    hf.comp (f := fun t => (t,x)) (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨hI ht,mem_univ _⟩
  calc _ = ∫⁻ t in Icc 0 s, liminf (fun n => ENNReal.ofReal (f (t,y n))) atTop := by
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        have hk : Continuous fun x : Space => f (t,x) :=
          hf.comp_continuous (Continuous.prodMk_right t) fun x => ⟨hI ht,mem_univ _⟩
        exact (((ENNReal.continuous_ofReal.comp hk).tendsto x).comp hl).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ t in Icc 0 s, ENNReal.ofReal (f (t,y n))) atTop :=
        lintegral_liminf_le' fun n => ((hc _).aemeasurable measurableSet_Icc).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall hy)

/-- The line integral of a continuous array at every label. -/
theorem line_remainder {ι : Type*} [Fintype ι] {E : ι → ChartPoint → ℝ}
    (hE : ∀ i, ContinuousOn (E i) (slab S)) (hs : s ∈ Icc 0 S) (x : Space) :
    ∫⁻ t in Icc 0 s, ENNReal.ofReal (G.n (t,x) * len E (t,x)) ≤
      ENNReal.ofReal √s * G.mixed 2 ⊤ E := by
  have H := G.metricFamily
  have hI : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hs.2
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 s) :
      ENNReal.ofReal (G.n (t,x) * len E (t,x)) ≤ G.leafSize t ⊤ E := by
    rw [H.leafSize_top hE (hI ht)]
    exact le_iSup_of_le x (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (len_nonneg _ _) (G.lapse _ ⟨hI ht,mem_univ _⟩)))
  refine (setLIntegral_mono' measurableSet_Icc h₁).trans ?_
  have hm : AEMeasurable (fun t => G.leafSize t ⊤ E) (volume.restrict (Icc 0 s)) :=
    (H.leafSize_aemeasurable (.of_continuous hE) ⊤).mono_measure (Measure.restrict_mono hI le_rfl)
  have h₂ := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc 0 s))
    Real.HolderConjugate.two_two (aemeasurable_const (b := (1:ℝ≥0∞))) hm
  simp only [Pi.mul_apply,one_mul,ENNReal.one_rpow,lintegral_one,Measure.restrict_apply_univ,
    Real.volume_Icc,sub_zero] at h₂
  refine h₂.trans (mul_le_mul' (le_of_eq ?_) ?_)
  · rw [ENNReal.ofReal_rpow_of_nonneg hs.1 (by norm_num),← Real.sqrt_eq_rpow]
  · rw [Optical.Lapse.Fields.mixed_leafSize,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat,enorm_eq_self]
    exact ENNReal.rpow_le_rpow (lintegral_mono_set hI) (by norm_num)

variable {W : Fin 3 × Pair → ChartPoint → ℝ}

/-- The length of k through the rows of the curl and the difference E. -/
theorem second_rows (W : Fin 3 × Pair → ChartPoint → ℝ) {z : ChartPoint} (hz : z ∈ slab S) :
    arrayNorm (fun p : Fin 3 × Fin 3 => G.kk p.1 p.2 z) ≤
      (∑ i : Fin 3, ∑ p : Fin 3 × Fin 3,
        |∑ a, epsilon i a p.1 * G.ds (W (p.1,boost p.2)) a z|) + len (G.defect W) z := by
  let P (p : Fin 3 × Fin 3) : ℝ := ∑ a, ∑ l, epsilon p.1 a l * G.ds (W (l,boost p.2)) a z
  have h : (fun p : Fin 3 × Fin 3 => G.kk p.1 p.2 z) =
      P + fun p => G.defect W (p.1,boost p.2) z := funext fun p => G.kk_split W hz p.1 p.2
  rw [h]
  refine (DivCurl.arrayNorm_add _ _).trans (add_le_add ((norm_le_sum P).trans ?_)
    (arrayNorm_injective boost_entry_injective fun a => G.defect W a z))
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (congrArg abs Finset.sum_comm).trans_le ?_
  exact Finset.abs_sum_le_sum_abs _ _

/-- The line integrals of `n|k|` at every label. -/
theorem line_second (hW : ∀ a, ContDiffOn ℝ ∞ (W a) (slab S)) (X : ∀ a, G.RadialData (W a))
    (hb : ∀ σ θ, ∀ z ∈ slab S, G.phases.slope σ θ z ≤ 2) (hs : s ∈ Icc 0 S) (x : Space) :
    ∫⁻ t in Icc 0 s, ENNReal.ofReal (G.n (t,x) *
        arrayNorm fun p : Fin 3 × Fin 3 => G.kk p.1 p.2 (t,x)) ≤
      ENNReal.ofReal (12 * Real.pi * √s) * ENNReal.ofReal (∑ a, (X a).budget) +
        ENNReal.ofReal √s * G.mixed 2 ⊤ (G.defect W) := by
  have cn : ContinuousOn G.n (slab S) := G.lapse_smooth.continuousOn
  have ck : ContinuousOn (fun z => arrayNorm fun p : Fin 3 × Fin 3 => G.kk p.1 p.2 z)
      (slab S) := (continuousOn_finsetSum _ fun p _ =>
    (G.kk_smooth p.1 p.2).continuousOn.pow 2).sqrt
  refine line_dense (cn.mul ck) hs ?_ x
  let r (y : Fin 3 × (Fin 3 × Fin 3)) (z : ChartPoint) : ℝ :=
    G.n z * |∑ a, epsilon y.1 a y.2.1 * G.ds (W (y.2.1,boost y.2.2)) a z|
  have hI : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hs.2
  have cr (y) : ContinuousOn (r y) (slab S) := cn.mul (continuousOn_finsetSum _ fun a _ =>
    continuousOn_const.mul (G.ds_smooth (hW _) a).continuousOn).abs
  filter_upwards [ae_all_iff.mpr fun y : Fin 3 × (Fin 3 × Fin 3) =>
    G.line_row (X (y.2.1,boost y.2.2)) (hW _) hb y.1 y.2.1] with x hx
  have mr (y) : AEMeasurable (fun t => ENNReal.ofReal (r y (t,x))) (volume.restrict (Icc 0 s)) :=
    (((cr y).comp (f := fun t => (t,x)) (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨hI ht,mem_univ _⟩).aemeasurable measurableSet_Icc).ennreal_ofReal
  let P : ℝ≥0∞ := ENNReal.ofReal (∑ a, (X a).budget)
  have hP : ∑ p : Fin 3 × Fin 3, ENNReal.ofReal (X (p.1,boost p.2)).budget ≤ P := by
    rw [show P = _ from ENNReal.ofReal_sum_of_nonneg fun a _ => (X a).budget_nonneg]
    exact (Finset.sum_map Finset.univ ⟨_,boost_entry_injective⟩
      fun a => ENNReal.ofReal (X a).budget).symm.trans_le
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  calc _ ≤ ∫⁻ t in Icc 0 s, (∑ y, ENNReal.ofReal (r y (t,x))) +
          ENNReal.ofReal (G.n (t,x) * len (G.defect W) (t,x)) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have hz : ((t,x) : ChartPoint) ∈ slab S := ⟨hI ht,mem_univ _⟩
        have hn := (G.n_pos hz).le
        have hr (y) : 0 ≤ r y (t,x) := mul_nonneg hn (abs_nonneg _)
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hr y,← ENNReal.ofReal_add
          (Finset.sum_nonneg fun y _ => hr y) (mul_nonneg hn (len_nonneg _ _))]
        refine ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_left (G.second_rows W hz) hn).trans (le_of_eq ?_))
        rw [mul_add,← Fintype.sum_prod_type',Finset.mul_sum]
    _ = (∑ y, ∫⁻ t in Icc 0 s, ENNReal.ofReal (r y (t,x))) +
          ∫⁻ t in Icc 0 s, ENNReal.ofReal (G.n (t,x) * len (G.defect W) (t,x)) := by
        rw [lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun y _ => mr y),
          lintegral_finsetSum' _ fun y _ => mr y]
    _ ≤ (∑ y : Fin 3 × (Fin 3 × Fin 3), ENNReal.ofReal (4 * Real.pi * √s) *
          ENNReal.ofReal (X (y.2.1,boost y.2.2)).budget) +
            ENNReal.ofReal √s * G.mixed 2 ⊤ (G.defect W) :=
        add_le_add (Finset.sum_le_sum fun y _ => hx y s hs)
          (G.line_remainder (G.defect_continuous hW) hs x)
    _ ≤ _ := by
        refine add_le_add_left ?_ _
        have h₃ : ∑ y : Fin 3 × (Fin 3 × Fin 3),
            ENNReal.ofReal (X (y.2.1,boost y.2.2)).budget ≤ ENNReal.ofReal 3 * P := by
          rw [Fintype.sum_prod_type]
          refine (Finset.sum_le_sum fun _ _ => hP).trans (le_of_eq ?_)
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
            ENNReal.ofReal_ofNat]
          rfl
        rw [← Finset.mul_sum]
        refine (mul_le_mul_right h₃ _).trans (le_of_eq ?_)
        rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
        exact congrArg (fun r => ENNReal.ofReal r * P) (by ring)

end Curvature.Strategy.Provisional.Geometry
