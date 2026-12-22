import Curvature.Elliptic.ReferenceLapse.Quotient.Identity
import Curvature.Harmonic.TensorNorm
import Curvature.Hilbert.Commuted.Norm
import Curvature.Measure.CoordinateDensity.Differential

/-!
# Spatial derivative bounds for the quotient w/n

Lemma `st:fd154-1:quotient`. The two identities for the gradient and the Hessian of `u = w/n` are
bounded in the metric product norm with `n⁻¹ ≤ 2`. Hölder with the exponents `(6,q,p)` and
`(6,2,3/2)` gives the estimates. They are stated for extended norms, so the finiteness of the
norms on the right is not needed as a hypothesis.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Elliptic.ReferenceLapse
open Tensor
open Hilbert.Commuted (norm_product)

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {n w : M → ℝ}

/-- The length `|∇f|` of the gradient of a scalar. -/
def gradientLength (f : M → ℝ) (x : M) : ℝ :=
  hg.tensorNorm (covariantDerivative Initial.basis hg.toSmoothMetric (Tensor.scalar X f) x)

/-- The length `|∇²f|` of the covariant Hessian of a scalar in the metric product norm. -/
def hessianLength (f : M → ℝ) (x : M) : ℝ :=
  hg.tensorNorm (hessian Initial.basis hg.toSmoothMetric f x)

theorem gradientLength_nonneg (f : M → ℝ) (x : M) : 0 ≤ gradientLength hg f x :=
  Real.sqrt_nonneg _

theorem hessianLength_nonneg (f : M → ℝ) (x : M) : 0 ≤ hessianLength hg f x :=
  Real.sqrt_nonneg _

/-- The gradient length is the length of the differential used for scalar functions. -/
theorem gradientLength_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    gradientLength hg f x = CoordinateDensity.differentialLength g f x := by
  rw [CoordinateDensity.differentialLength_real]
  refine (Real.sqrt_sq (gradientLength_nonneg hg f x)).symm.trans (congrArg Real.sqrt ?_)
  exact (Bochner.df_norm hg hf Initial.basis x).trans (hg.gradient_pairing f x _)

section Norm

variable {r s : ℕ} {p : M}

theorem tensorNorm_add (A B : Tensor (TangentSpace I p) r s) :
    hg.tensorNorm (A + B) ≤ hg.tensorNorm A + hg.tensorNorm B := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp) p
  exact (metricNorm_properties (L := hg.flat p) (b := e.val) (fun i j => e.property i j)
    A B 0).2.1

theorem tensorNorm_smul (c : ℝ) (A : Tensor (TangentSpace I p) r s) :
    hg.tensorNorm (c • A) = |c| * hg.tensorNorm A := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp) p
  exact (metricNorm_properties (L := hg.flat p) (b := e.val) (fun i j => e.property i j)
    A A c).2.2

theorem tensorNorm_sub (A B : Tensor (TangentSpace I p) r s) :
    hg.tensorNorm (A - B) ≤ hg.tensorNorm A + hg.tensorNorm B := by
  have h := tensorNorm_add hg A ((-1:ℝ) • B)
  have he : (-1:ℝ) • B = -B := neg_one_smul ℝ B
  rwa [tensorNorm_smul,abs_neg,abs_one,one_mul,he,← sub_eq_add_neg] at h

end Norm

section Pointwise

variable (hn : ContMDiff I 𝓘(ℝ,ℝ) ∞ n) (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w) (h : ∀ x, 1/2 ≤ n x)
include hn hw h

theorem gradient_pointwise (x : M) : gradientLength hg (w / n) x ≤
    2 * gradientLength hg w x + 4 * (|w x| * gradientLength hg n x) := by
  have h₀ (x) : 0 < n x := one_half_pos.trans_le (h x)
  have hi : (n x)⁻¹ ≤ 2 := (inv_anti₀ one_half_pos (h x)).trans_eq (by norm_num)
  have hp : 0 < (n x)⁻¹ := inv_pos.mpr (h₀ x)
  have hs : (n x)⁻¹ ^ 2 ≤ 4 := (pow_le_pow_left₀ hp.le hi 2).trans_eq (by norm_num)
  have ha := gradientLength_nonneg hg w x
  have hb := gradientLength_nonneg hg n x
  rw [gradientLength,quotient_gradient _ _ hn hw fun x => (h₀ x).ne']
  refine (tensorNorm_sub hg _ _).trans ?_
  rw [tensorNorm_smul,tensorNorm_smul,abs_of_pos hp,abs_mul,abs_of_pos (pow_pos hp 2),mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hi ha)
    (mul_le_mul_of_nonneg_right hs (mul_nonneg (abs_nonneg _) hb))

theorem hessian_pointwise (x : M) : hessianLength hg (w / n) x ≤
    2 * hessianLength hg w x + 8 * (gradientLength hg n x * gradientLength hg w x) +
      4 * (|w x| * hessianLength hg n x) + 16 * (|w x| * gradientLength hg n x ^ 2) := by
  have h₀ (x) : 0 < n x := one_half_pos.trans_le (h x)
  have hi : (n x)⁻¹ ≤ 2 := (inv_anti₀ one_half_pos (h x)).trans_eq (by norm_num)
  have hp : 0 < (n x)⁻¹ := inv_pos.mpr (h₀ x)
  have hs : (n x)⁻¹ ^ 2 ≤ 4 := (pow_le_pow_left₀ hp.le hi 2).trans_eq (by norm_num)
  have ht : 2 * (n x)⁻¹ ^ 3 ≤ 16 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le hi 3) zero_le_two).trans_eq (by norm_num)
  have ha := gradientLength_nonneg hg w x
  have hb := gradientLength_nonneg hg n x
  have hc := hessianLength_nonneg hg w x
  have hd := hessianLength_nonneg hg n x
  rw [hessianLength,quotient_hessian _ _ hn hw fun x => (h₀ x).ne']
  refine (tensorNorm_add hg _ _).trans (add_le_add ((tensorNorm_sub hg _ _).trans
    (add_le_add ((tensorNorm_sub hg _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rw [tensorNorm_smul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hi hc
  · rw [tensorNorm_smul,abs_of_pos (pow_pos hp 2)]
    refine (mul_le_mul hs (tensorNorm_add hg _ _) (Real.sqrt_nonneg _) (by norm_num)).trans_eq ?_
    rw [norm_product,norm_product]
    change 4 * (gradientLength hg n x * gradientLength hg w x +
      gradientLength hg w x * gradientLength hg n x) = _
    ring
  · rw [tensorNorm_smul,abs_mul,abs_of_pos (pow_pos hp 2),mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (mul_nonneg (abs_nonneg _) hd)
  · rw [tensorNorm_smul,norm_product,abs_mul,abs_of_pos (by positivity),mul_assoc,sq]
    exact mul_le_mul_of_nonneg_right ht (mul_nonneg (abs_nonneg _) (mul_nonneg hb hb))

end Pointwise

section Holder

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a c d : Y → ℝ} {p q r : ℝ≥0∞}

/-- One product with a numerical factor. -/
theorem product_bound [ENNReal.HolderTriple p q r] (hc : AEStronglyMeasurable c μ)
    (hd : AEStronglyMeasurable d μ) {k : ℝ} (hk : 0 ≤ k) :
    eLpNorm (fun x => k * (|c x| * d x)) r μ ≤
      ENNReal.ofReal k * (eLpNorm c p μ * eLpNorm d q μ) := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := c • d) (c := k) (.of_forall fun x => ?_)
    r).trans (mul_le_mul_right (eLpNorm_smul_le_mul_eLpNorm hd hc) _)
  rw [norm_mul,Real.norm_of_nonneg hk,Pi.smul_apply',norm_smul,norm_mul,Real.norm_eq_abs |c x|,
    abs_abs,Real.norm_eq_abs (c x)]

theorem scale_bound {k : ℝ} (hk : 0 ≤ k) :
    eLpNorm (fun x => k * a x) r μ ≤ ENNReal.ofReal k * eLpNorm a r μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
    rw [norm_mul,Real.norm_of_nonneg hk]) r

/-- The four terms of the second estimate. The exponents are `(6,2,3/2)` in each product. -/
theorem four_bound {k l m : Y → ℝ} (ha : AEStronglyMeasurable a μ) (hc : AEStronglyMeasurable c μ)
    (hd : AEStronglyMeasurable d μ) (hk : AEStronglyMeasurable k μ) (hl : AEStronglyMeasurable l μ)
    (h : ∀ x, ‖m x‖ ≤ 2 * k x + 8 * (|d x| * c x) + 4 * (|a x| * l x) + 16 * (|a x| * d x ^ 2)) :
    eLpNorm m (3/2) μ ≤ 2 * eLpNorm k (3/2) μ + 8 * (eLpNorm d 6 μ * eLpNorm c 2 μ) +
      4 * (eLpNorm a 6 μ * eLpNorm l 2 μ) + 16 * (eLpNorm a 6 μ * eLpNorm d 4 μ ^ 2) := by
  haveI : ENNReal.HolderTriple 6 2 (3/2) :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hp : (1:ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  have hs : eLpNorm (fun x => d x ^ 2) 2 μ = eLpNorm d 4 μ ^ 2 := by
    have he := eLpNorm_norm_rpow (p := 2) (μ := μ) d (zero_lt_two : (0:ℝ) < 2)
    rw [show (2:ℝ≥0∞) * ENNReal.ofReal 2 = 4 by rw [ENNReal.ofReal_ofNat]; norm_num,
      ENNReal.rpow_two] at he
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using he
  have t₁ := hk.const_mul 2
  have t₂ : AEStronglyMeasurable (fun x => 8 * (|d x| * c x)) μ := (hd.norm.mul hc).const_mul 8
  have t₃ : AEStronglyMeasurable (fun x => 4 * (|a x| * l x)) μ := (ha.norm.mul hl).const_mul 4
  have t₄ : AEStronglyMeasurable (fun x => 16 * (|a x| * d x ^ 2)) μ :=
    (ha.norm.mul (hd.pow 2)).const_mul 16
  refine (eLpNorm_mono_real h).trans ((eLpNorm_add_le ((t₁.add t₂).add t₃) t₄ hp).trans
    (add_le_add ((eLpNorm_add_le (t₁.add t₂) t₃ hp).trans (add_le_add
      ((eLpNorm_add_le t₁ t₂ hp).trans (add_le_add ?_ ?_)) ?_)) ?_))
  · exact (scale_bound zero_le_two).trans_eq (by norm_num)
  · exact (product_bound (p := 6) (q := 2) hd hc (by norm_num)).trans_eq (by norm_num)
  · exact (product_bound (p := 6) (q := 2) ha hl (by norm_num)).trans_eq (by norm_num)
  · rw [← hs]
    exact (product_bound (d := fun x => d x ^ 2) (p := 6) (q := 2) ha (hd.pow 2)
      (by norm_num)).trans_eq (by norm_num)

end Holder

section Integrated

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ X)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem gradientLength_continuous {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
    Continuous (gradientLength hg f) :=
  continuousOn_univ.mp (hg.tensorNorm_regularOn (smooth_covariantDerivative hg.toSmoothMetric
    isOpen_univ (smooth_scalar Initial.basis isOpen_univ hf.contMDiffOn)))

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem hessianLength_continuous {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
    Continuous (hessianLength hg f) :=
  continuousOn_univ.mp (hg.tensorNorm_regularOn (smooth_covariantDerivative hg.toSmoothMetric
    isOpen_univ (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
      (smooth_scalar Initial.basis isOpen_univ hf.contMDiffOn))))

variable (hn : ContMDiff I 𝓘(ℝ,ℝ) ∞ n) (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w) (h : ∀ x, 1/2 ≤ n x)
include hn hw h

/-- The first estimate for all exponents with `1/6 + 1/q = 1/p` and `p ≥ 1`. -/
theorem gradient_quotient {p q : ℝ≥0∞} [ENNReal.HolderTriple 6 q p] (hp : 1 ≤ p) :
    eLpNorm (gradientLength hg (w / n)) p (hg.volumeMeasure b) ≤
      2 * eLpNorm (gradientLength hg w) p (hg.volumeMeasure b) +
        4 * (eLpNorm w 6 (hg.volumeMeasure b) *
          eLpNorm (gradientLength hg n) q (hg.volumeMeasure b)) := by
  have ha := (gradientLength_continuous hg hw).aestronglyMeasurable (μ := hg.volumeMeasure b)
  have hd := (gradientLength_continuous hg hn).aestronglyMeasurable (μ := hg.volumeMeasure b)
  have hc := hw.continuous.aestronglyMeasurable (μ := hg.volumeMeasure b)
  refine (eLpNorm_mono_real (g := (fun x => 2 * gradientLength hg w x) +
    fun x => 4 * (|w x| * gradientLength hg n x)) fun x => ?_).trans
      ((eLpNorm_add_le (ha.const_mul 2) ((hc.norm.mul hd).const_mul 4) hp).trans
        (add_le_add ((scale_bound zero_le_two).trans_eq (by norm_num))
          ((product_bound (p := 6) (q := q) hc hd (by norm_num)).trans_eq (by norm_num))))
  rw [Real.norm_of_nonneg (gradientLength_nonneg hg _ x)]
  exact gradient_pointwise hg hn hw h x

/-- The second estimate, with the exponents `(6,2,3/2)` in the three products. -/
theorem hessian_quotient :
    eLpNorm (hessianLength hg (w / n)) (3/2) (hg.volumeMeasure b) ≤
      2 * eLpNorm (hessianLength hg w) (3/2) (hg.volumeMeasure b) +
        8 * (eLpNorm (gradientLength hg n) 6 (hg.volumeMeasure b) *
          eLpNorm (gradientLength hg w) 2 (hg.volumeMeasure b)) +
        4 * (eLpNorm w 6 (hg.volumeMeasure b) *
          eLpNorm (hessianLength hg n) 2 (hg.volumeMeasure b)) +
        16 * (eLpNorm w 6 (hg.volumeMeasure b) *
          eLpNorm (gradientLength hg n) 4 (hg.volumeMeasure b) ^ 2) := by
  have h₁ := (gradientLength_continuous hg hw).aestronglyMeasurable (μ := hg.volumeMeasure b)
  have h₂ := (gradientLength_continuous hg hn).aestronglyMeasurable (μ := hg.volumeMeasure b)
  have h₃ := (hessianLength_continuous hg hw).aestronglyMeasurable (μ := hg.volumeMeasure b)
  have h₄ := (hessianLength_continuous hg hn).aestronglyMeasurable (μ := hg.volumeMeasure b)
  refine four_bound hw.continuous.aestronglyMeasurable h₁ h₂ h₃ h₄ fun x => ?_
  rw [Real.norm_of_nonneg (hessianLength_nonneg hg _ x),
    abs_of_nonneg (gradientLength_nonneg hg n x)]
  exact hessian_pointwise hg hn hw h x

/-- **Lemma** `st:fd154-1:quotient`. Here `u = w/n` with `n ≥ 1/2`. The first two bounds are the
pairs `(p,q) = (2,3)` and `(3,6)`. -/
theorem quotient :
    (eLpNorm (gradientLength hg (w / n)) 2 (hg.volumeMeasure b) ≤
      2 * eLpNorm (gradientLength hg w) 2 (hg.volumeMeasure b) +
        4 * (eLpNorm w 6 (hg.volumeMeasure b) *
          eLpNorm (gradientLength hg n) 3 (hg.volumeMeasure b))) ∧
    (eLpNorm (gradientLength hg (w / n)) 3 (hg.volumeMeasure b) ≤
      2 * eLpNorm (gradientLength hg w) 3 (hg.volumeMeasure b) +
        4 * (eLpNorm w 6 (hg.volumeMeasure b) *
          eLpNorm (gradientLength hg n) 6 (hg.volumeMeasure b))) ∧
    eLpNorm (hessianLength hg (w / n)) (3/2) (hg.volumeMeasure b) ≤
      2 * eLpNorm (hessianLength hg w) (3/2) (hg.volumeMeasure b) +
        8 * (eLpNorm (gradientLength hg n) 6 (hg.volumeMeasure b) *
          eLpNorm (gradientLength hg w) 2 (hg.volumeMeasure b)) +
        4 * (eLpNorm w 6 (hg.volumeMeasure b) *
          eLpNorm (hessianLength hg n) 2 (hg.volumeMeasure b)) +
        16 * (eLpNorm w 6 (hg.volumeMeasure b) *
          eLpNorm (gradientLength hg n) 4 (hg.volumeMeasure b) ^ 2) := by
  haveI : ENNReal.HolderTriple 6 6 3 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  haveI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  exact ⟨gradient_quotient hg b hn hw h (by norm_num),gradient_quotient hg b hn hw h (by norm_num),
    hessian_quotient hg b hn hw h⟩

end Integrated

end Curvature.Elliptic.ReferenceLapse
