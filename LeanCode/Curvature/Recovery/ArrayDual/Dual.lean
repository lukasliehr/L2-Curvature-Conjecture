import Curvature.ProductSlab.Sources.LowLeaf
import Curvature.Recovery.ArrayDual.Divergence

/-!
# Dual estimates for scalar and divergence sources

Lemma `st:fd171-2:dual`. On a leaf the Sobolev inequality for the test gives
`‖Q‖_* ≤ C_S ‖Q‖_{6/5}`, and integration by parts gives `‖div Y‖_* ≤ ‖Y‖_2`. The identity
`e_iG = div (G e_i) - G div e_i` with `|div e_i| ≤ √3 |A|` reduces a frame derivative to these two
cases. The dual norm of a smooth source is measurable in time, so the bounds can be integrated.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Framed (len)
open GlobalChart (sobolevFactor)
open ReferenceLapse (one_le_sobolev)
open Restart.Completed (Positive length pair pair_frame)
open Sobolev.Homogeneous (Test)

variable {Λ L S m s t : ℝ} {Q G : ChartPoint → ℝ} {Y : ChartPoint → ChartSpace}
  {z : ChartPoint}

/-- The inequality `|U v| ≤ |v| |U|` for a covector and a vector. -/
theorem abs_apply_le_length {B : Form ChartSpace} (hB : Positive B) (U : ChartSpace →L[ℝ] ℝ)
    (v : ChartSpace) : |U v| ≤ √(B v v) * length B U := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  have hv (a : Fin 3) : B v (b a) = b.repr v a := by
    have h (i j : Fin 3) : B (b i) (b j) = if i = j then 1 else 0 := hb i j
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,h,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have h (W : ChartSpace →L[ℝ] ℝ) : pair B W (B v) = W v := by
    rw [pair_frame hb]
    conv_rhs => rw [← b.sum_repr v,map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul,smul_eq_mul,hv]
    rfl
  have h₁ := hB.abs_pair_le U (B v)
  rwa [h U,mul_comm,length,h (B v)] at h₁

private theorem exponents_six : (6/5:ℝ≥0∞)⁻¹ + 6⁻¹ = 1⁻¹ := by
  rw [ENNReal.inv_div (.inl (by norm_num)) (.inl (by norm_num)),← ENNReal.toReal_eq_toReal_iff'
    (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem exponents_two_three : (2:ℝ≥0∞)⁻¹ + 3⁻¹ = (6/5)⁻¹ := by
  rw [ENNReal.inv_div (.inl (by norm_num)) (.inl (by norm_num)),← ENNReal.toReal_eq_toReal_iff'
    (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/-- Hölder's inequality for the integral of a product of two real functions. -/
theorem abs_integral_le_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℝ}
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1] (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) (hf : ∀ x, |f x| ≤ |g x| * |h x|) :
    ENNReal.ofReal |∫ x, f x ∂μ| ≤ eLpNorm g p μ * eLpNorm h q μ := by
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_mono fun x => ?_).trans (eLpNorm_smul_le_mul_eLpNorm hh hg)
  exact (hf x).trans_eq (abs_mul _ _).symm

namespace Fields

variable {B : Fields s} {ι : Type*} [Fintype ι]

theorem leafSize_unit (B : Fields s) (t : ℝ) (p : ℝ≥0∞) (f : ChartPoint → ℝ) :
    B.leafSize t p (fun _ : Unit => f) = eLpNorm (fun x => f (t,x)) p (B.leaf t) := by
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  have h : √(∑ _ : Unit, f (t,x) ^ 2) = |f (t,x)| := len_unit f (t,x)
  rw [h,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]

theorem scalarDual_congr {Q' : ChartPoint → ℝ} (h : ∀ x, Q (t,x) = Q' (t,x)) :
    B.scalarDual t Q = B.scalarDual t Q' := by
  simp only [scalarDual,h]

theorem MetricFamily.scalarDual_sub_le (H : B.MetricFamily) {Q' : ChartPoint → ℝ}
    (hQ : ContinuousOn Q (slab s)) (hQ' : ContinuousOn Q' (slab s)) (ht : t ∈ Icc 0 s) :
    B.scalarDual t (fun z => Q z - Q' z) ≤ B.scalarDual t Q + B.scalarDual t Q' := by
  have h := H.scalarDual_sum_le ht (Finset.univ : Finset (Fin 2)) (Q := ![Q,fun z => -1 * Q' z])
    (Fin.forall_fin_two.mpr ⟨hQ,continuousOn_const.mul hQ'⟩)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  rw [H.scalarDual_smul ht,abs_neg,abs_one,ENNReal.ofReal_one,one_mul] at h
  refine le_of_eq_of_le (scalarDual_congr fun x => ?_) h
  ring

/-- Integration in time of a bound on the leaves. -/
theorem MetricFamily.mixedDual_le (H : B.MetricFamily) {U : ι → ChartPoint → ℝ} {c p : ℝ≥0∞}
    (hU : BorelArray s U) (h : ∀ t ∈ Icc 0 s, B.scalarDual t Q ≤ c * B.leafSize t p U) :
    B.mixedDual Q ≤ c * B.mixed 2 p U := by
  rw [mixedDual_eq,mixed_leafSize,
    ← ProductSlab.TimeNorms.const_mul (H.leafSize_aemeasurable hU p) two_ne_zero c]
  exact ProductSlab.TimeNorms.mono ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall h))

/-- The estimate of a scalar source on a leaf. -/
theorem Comparison.scalarDual_source (H : B.Comparison Λ) (hQ : ContinuousOn Q (slab s))
    (ht : t ∈ Icc 0 s) : B.scalarDual t Q ≤
      ENNReal.ofReal (sobolevFactor Λ) * B.leafSize t (6/5) (fun _ : Unit => Q) := by
  refine (H.toMetricFamily.scalarDual_le_iff ht).mpr fun φ => ?_
  haveI : ENNReal.HolderTriple (6/5) 6 1 := ⟨exponents_six⟩
  refine (abs_integral_le_mul (p := 6/5) (q := 6)
    (scalar_slice hQ ht).aestronglyMeasurable φ.contDiff.continuous.aestronglyMeasurable
      fun x => (abs_mul _ _).le).trans ?_
  rw [leafSize_unit,mul_comm (ENNReal.ofReal _),mul_assoc]
  exact mul_le_mul_right (H.sobolev ht φ) _

theorem MetricFamily.tangentLength_continuous (H : B.MetricFamily)
    (hY : ContinuousOn Y (slab s)) : ContinuousOn (B.tangentLength Y) (slab s) :=
  (((Framed.regular H.smooth).continuousOn.clm_apply hY).clm_apply hY).sqrt

/-- The estimate of a divergence on a leaf. -/
theorem MetricFamily.scalarDual_divergence (H : B.MetricFamily) (hY : ContDiffOn ℝ ∞ Y (slab s))
    (ht : t ∈ Icc 0 s) : B.scalarDual t (B.leafDivergence Y) ≤
      B.leafSize t 2 (fun _ : Unit => B.tangentLength Y) := by
  refine (H.scalarDual_le_iff ht).mpr fun φ => ?_
  rw [H.leaf_parts hY ht φ,abs_neg,leafSize_unit]
  refine abs_integral_le_mul (p := 2) (q := 2)
    (scalar_slice (H.tangentLength_continuous hY.continuousOn) ht).aestronglyMeasurable
    (Recovery.ArrayDual.length_continuous (H.leafAt ht).continuous (H.leafAt ht).positive
      (Recovery.ArrayDual.test_differential φ).1).aestronglyMeasurable fun x => ?_
  rw [abs_of_nonneg (show 0 ≤ B.tangentLength Y (t,x) from Real.sqrt_nonneg _),
    abs_of_nonneg (Recovery.ArrayDual.length_nonneg _ _)]
  exact abs_apply_le_length (H.positive_at ⟨ht,mem_univ x⟩) (fderiv ℝ φ x) (Y (t,x))

end Fields

namespace Framed

variable (B : Framed s)

/-- The frame vectors have length one on the leaves. -/
theorem tangentLength_single (hz : z ∈ slab s) (G : ChartPoint → ℝ) (i : Fin 3) :
    B.tangentLength (fun y => G y • (B.e i.succ y).2) z = |G z| := by
  have h : B.g z (B.e i.succ z).2 (B.e i.succ z).2 = 1 := by
    have h := B.leafFrame_ortho hz i i
    rw [B.leafFrame_apply hz,if_pos rfl] at h
    exact h
  rw [Fields.tangentLength,map_smul,map_smul,_root_.smul_apply,h,smul_eq_mul,smul_eq_mul,mul_one]
  exact Real.sqrt_mul_self_eq_abs _

/-- The estimate of a frame derivative on a leaf. -/
theorem scalarDual_frame (H : B.Comparison Λ) (hG : ContDiffOn ℝ ∞ G (slab s)) (ht : t ∈ Icc 0 s)
    (i : Fin 3) : B.scalarDual t (B.ds G i) ≤
      (1 + ENNReal.ofReal (√3 * sobolevFactor Λ) * B.leafSize t 3 B.pairs) *
        B.leafSize t 2 (fun _ : Unit => G) := by
  let Y : ChartPoint → ChartSpace := fun y => G y • (B.e i.succ y).2
  let R : ChartPoint → ℝ := fun y => G y * B.rotationTrace i y
  have hY : ContDiffOn ℝ ∞ Y (slab s) := hG.smul (B.e_smooth i.succ).snd
  have hR : ContDiffOn ℝ ∞ R (slab s) := hG.mul (B.rotationTrace_smooth i)
  have hd : ContinuousOn (B.leafDivergence Y) (slab s) :=
    ((B.ds_smooth hG i).add hR).continuousOn.congr fun y hy => B.leafDivergence_single hG hy i
  have h₁ : B.scalarDual t (B.leafDivergence Y) ≤ B.leafSize t 2 (fun _ : Unit => G) := by
    refine (H.scalarDual_divergence hY ht).trans (Fields.leafSize_mono ht fun y hy => ?_)
    rw [Fields.len_unit,Fields.len_unit,B.tangentLength_single hy,abs_abs]
  have h₂ : B.leafSize t (6/5) (fun _ : Unit => R) ≤ B.leafSize t 2 (fun _ : Unit => G) *
      (ENNReal.ofReal √3 * B.leafSize t 3 B.pairs) := by
    refine (Fields.leafSize_product (U := fun _ : Unit => G) (V := fun _ : Unit =>
      B.rotationTrace i) (z₁ := 2) (z₂ := 3) (.of_continuous fun _ => hG.continuousOn)
        (.of_continuous fun _ => (B.rotationTrace_smooth i).continuousOn) ht (fun y _ => ?_)
          ?_).trans (mul_le_mul_right (Fields.leafSize_scale ht (Real.sqrt_nonneg _)
            fun y hy => ?_) _)
    · rw [Fields.len_unit,Fields.len_unit,Fields.len_unit]
      exact (abs_mul _ _).le
    · exact exponents_two_three
    · rw [Fields.len_unit]
      exact B.rotationTrace_le hy i
  calc B.scalarDual t (B.ds G i)
      = B.scalarDual t (fun z => B.leafDivergence Y z - R z) :=
        Fields.scalarDual_congr fun x => by
          rw [B.leafDivergence_single hG ⟨ht,mem_univ x⟩,add_sub_cancel_right]
    _ ≤ B.scalarDual t (B.leafDivergence Y) + B.scalarDual t R :=
        H.scalarDual_sub_le hd hR.continuousOn ht
    _ ≤ B.leafSize t 2 (fun _ : Unit => G) + ENNReal.ofReal (sobolevFactor Λ) *
          (B.leafSize t 2 (fun _ : Unit => G) * (ENNReal.ofReal √3 * B.leafSize t 3 B.pairs)) :=
        add_le_add h₁ ((H.scalarDual_source hR.continuousOn ht).trans (mul_le_mul_right h₂ _))
    _ = _ := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        ring

end Framed

/-- **Lemma** `st:fd171-2:dual`. The norm of the leaf tangent field `Y` is the norm of its length,
and all divergences are leaf divergences. -/
theorem LowForcingData.dual_estimates (D : LowForcingData Λ L S m) :
    (∀ Q : ChartPoint → ℝ, ContDiffOn ℝ ∞ Q (slab S) → D.mixedDual Q ≤
      ENNReal.ofReal (sobolevFactor Λ ^ 2) * D.mixed 2 (6/5) (fun _ : Unit => Q)) ∧
    (∀ Y : ChartPoint → ChartSpace, ContDiffOn ℝ ∞ Y (slab S) →
      D.mixedDual (D.leafDivergence Y) ≤ D.mixed 2 2 (fun _ : Unit => D.tangentLength Y)) ∧
    ∀ G : ChartPoint → ℝ, ContDiffOn ℝ ∞ G (slab S) → ∀ i : Fin 3,
      D.mixedDual (D.ds G i) ≤
        (1 + ENNReal.ofReal (√3 * sobolevFactor Λ ^ 2) * D.mixed ⊤ 3 D.pairs) *
          D.mixed 2 2 (fun _ : Unit => G) := by
  have H := D.compared
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev D.one_le_Λ
  have h₂ : sobolevFactor Λ ≤ sobolevFactor Λ ^ 2 := le_self_pow₀ h₁ two_ne_zero
  refine ⟨fun Q hQ => H.mixedDual_le (.of_continuous fun _ => hQ.continuousOn) fun t ht =>
    (H.scalarDual_source hQ.continuousOn ht).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) _),fun Y hY => ?_,fun G hG i =>
        H.mixedDual_le (.of_continuous fun _ => hG.continuousOn) fun t ht =>
          (D.toFramed.scalarDual_frame H hG ht i).trans (mul_le_mul_left (add_le_add le_rfl
            (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₂
              (Real.sqrt_nonneg _))) (H.leafSize_le (fun j => (D.pairs_smooth j).continuousOn)
                (by norm_num) ht))) _)⟩
  have h := H.mixedDual_le (c := 1) (Q := D.leafDivergence Y) (p := 2)
    (U := fun _ : Unit => D.tangentLength Y)
    (.of_continuous fun _ => H.tangentLength_continuous hY.continuousOn) fun t ht => by
      rw [one_mul]
      exact H.scalarDual_divergence hY ht
  rwa [one_mul] at h

/-- The factor of a frame derivative depends only on `Λ`. -/
theorem LowForcingData.dual_factor (D : LowForcingData Λ L S m) :
    1 + ENNReal.ofReal (√3 * sobolevFactor Λ ^ 2) * D.mixed ⊤ 3 D.pairs ≤
      ENNReal.ofReal (1 + √3 * sobolevFactor Λ ^ 3) := by
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev D.one_le_Λ
  have h₀ : 0 ≤ sobolevFactor Λ := zero_le_one.trans h₁
  rw [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
    show √3 * sobolevFactor Λ ^ 3 = √3 * sobolevFactor Λ ^ 2 * sobolevFactor Λ by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ √3 * sobolevFactor Λ ^ 2)]
  refine add_le_add le_rfl (mul_le_mul_right ((D.pairs_bound ⟨by norm_num,by norm_num⟩).trans
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right h₀ D.small))) _)

end Curvature.Optical.Lapse
