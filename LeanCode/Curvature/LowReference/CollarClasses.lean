import Curvature.Connection.Fermi.Paths
import Curvature.LowReference.Cover
import Curvature.Strategy.NormalGraph.CollarArrays

/-!
# Coefficients on one member of the collar cover

For Lemma `st:fd180-8:global`. The product over a member `[a,b]` of the cover is a normal product of
its own with the given Levi-Civita connection. The collar supplies its coefficient paths, the smooth
Fermi frame F and the logarithm φ, so Lemma `st:fd198-1:fermi-paths` applies to `X = F exp φ`. The
derivative `Ẋ = n g⁻¹kX + F d exp(φ)[φ̇]` has slices in `L⁶` since k and `φ̇` have and all other
factors are bounded.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference

/-- On each ball the derivative of a smooth map is bounded. -/
theorem derivative_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) (R : ℝ) :
    ∃ C : ℝ, ∀ x y : E, ‖x‖ ≤ R → ‖fderiv ℝ f x y‖ ≤ C * ‖y‖ := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  exact ⟨C, fun x y hx => ContinuousLinearMap.le_of_opNorm_le _
    (hC x (mem_closedBall_zero_iff.mpr hx)) y⟩

/-- Slices of a smooth field are measurable. -/
theorem slice_measurable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s b t : ℝ}
    {f : Bel.ChartPoint → V} (hf : Bel.ChartSmooth (window s b) f) (ht : t ∈ Icc s b) :
    AEStronglyMeasurable (fun x : Harmonic.X => f (t,x)) volume :=
  (slice_smooth hf ht).continuous.aestronglyMeasurable

open scoped Curvature.Coulomb Curvature.Sobolev.Homogeneous

open Bel (ChartPoint ChartSmooth)
open Connection.Fermi (EllipticPath ProductPaths RotatedFrame)
open Coulomb (Mat₃ Skew₃)
open Coulomb.Window (BoundedPath SobolevPath product)
open Harmonic (X)
open Optical
open Optical.Lapse (Framed)
open Optical.NormalizedPhase.Interval
open Sobolev (axis classicalGradient)
open Strategy.NormalGraph (Collar cartesian columns curvatureArray metricArray mixedBasis
  secondArray secondArray_eq windowDerivative)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-! ### Sixth powers of matrices -/

/-- A matrix field is in `L⁶` if its entries are. -/
theorem matrix_memLp {p : ℝ≥0∞} {M : X → Mat₃}
    (h : ∀ i k, MemLp (fun x => M x i k) p volume) : MemLp M p volume := by
  have he : M = fun x => ∑ i, ∑ k, M x i k • Matrix.single i k (1:ℝ) := funext fun x => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (M x)]
    simp [Matrix.smul_single]
  rw [he]
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun k _ =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i k (1:ℝ) : Mat₃)).comp_memLp' (h i k)

/-! ### Smooth fields of a framed product -/

section Fields

variable {S : ℝ} (B : Framed S)

theorem slab_window : Lapse.slab S = window 0 S := rfl

theorem smooth_metric : ChartSmooth (window 0 S) fun z => metricArray B z.1 z.2 :=
  B.smooth_g.map cartesian.contDiff

theorem smooth_second : ChartSmooth (window 0 S) fun z => secondArray B z.1 z.2 := by
  have h : ContDiffOn ℝ ∞ (fun z => cartesian (B.product.k z)) (window 0 S) :=
    cartesian.contDiff.comp_contDiffOn B.second_smooth
  exact ((smooth_iff B.length).mpr h).congr fun z _ => secondArray_eq B z.1 z.2

theorem smooth_curvature : ChartSmooth (window 0 S) fun z => curvatureArray B z.1 z.2 := by
  have hb (i : Fin 4) : ContDiffOn ℝ ∞ (fun z => mixedBasis B z i) (window 0 S) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (B.e_smooth 0).congr fun z hz => (B.e_zero hz).symm
    · exact contDiffOn_const
  exact (smooth_iff B.length).mpr (contDiffOn_euclidean.mpr fun a =>
    (B.metric_smooth.clm_apply (((B.curvature_smooth.clm_apply (hb a.1)).clm_apply
      (hb a.2.1)).clm_apply (hb a.2.2.2))).clm_apply (hb a.2.2.1))

theorem smooth_frame : ChartSmooth (window 0 S) fun z => frameArray B z.1 z.2 := by
  refine (smooth_iff B.length).mpr ?_
  exact Coulomb.frameLinear.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => B.e_snd_smooth i)

end Fields

/-! ### The product over a shorter interval -/

section Restriction

variable {S a b : ℝ}

theorem window_slab {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPoint → F}
    (hf : ChartSmooth (window a b) f) : Slab.Smooth (Icc a b) f := fun z hz => by
  obtain ⟨g, D, ho, hd, hg, he⟩ := hf z hz
  exact Slab.germ_iff.mpr ⟨D, g, ho, hd, hg, he⟩

variable (B : Framed S) (hab : a < b) (hs : Icc a b ⊆ Icc 0 S)

/-- The normal product over the interval `[a,b]`. -/
def restrict : SlabMetric (Time.Domain.closedInterval hab) where
  n := B.n
  h := B.g
  smooth_n := window_slab (B.smooth_n.mono (prod_mono_left hs))
  smooth_h := window_slab (B.smooth_g.mono (prod_mono_left hs))
  n_pos hp := B.n_pos ⟨hs hp.1, mem_univ _⟩
  h_symm hp := B.symmetric _ ⟨hs hp.1, mem_univ _⟩
  h_pos hp := B.positive ⟨hs hp.1, mem_univ _⟩

variable {B}

include hab hs in
theorem restrict_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPoint → F}
    {z : ChartPoint} (hz : z ∈ window a b) (hf : DifferentiableWithinAt ℝ f (Lapse.slab S) z) :
    fderivWithin ℝ f (window a b) z = fderivWithin ℝ f (Lapse.slab S) z :=
  (hf.hasFDerivWithinAt.mono (prod_mono_left hs)).fderivWithin (window_unique hab z hz)

/-- The connection of the shorter product is the given one. -/
theorem restrict_cov {z : ChartPoint} (hz : z ∈ window a b) (Y : ChartPoint → ChartPoint)
    (u : ChartPoint) : (restrict B hab hs).cov Y z u = windowDerivative B a b Y z u := by
  have hm : DifferentiableWithinAt ℝ B.metric (Lapse.slab S) z :=
    (B.metric_smooth z ⟨hs hz.1, mem_univ _⟩).differentiableWithinAt (by simp)
  have hΓ : (restrict B hab hs).Γ z = B.Γ z :=
    congrArg (fun L => (ContinuousLinearMap.compL ℝ ChartPoint (Chart.Lin ChartPoint ℝ) ChartPoint
      (B.metric z).inverse).comp (Chart.koszul L)) (restrict_deriv hab hs hz hm)
  rw [SlabMetric.cov_apply, hΓ]
  rfl

theorem restrict_array (t : ℝ) (x : X) :
    Coulomb.Leaf.array (restrict B hab hs) t x = metricArray B t x := by
  rw [Strategy.NormalGraph.metricArray_matrix]
  rfl

/-- The second form of the shorter product is the given one. -/
theorem restrict_second {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    Coulomb.Leaf.secondArray (restrict B hab hs) t x = secondArray B t x := by
  have hz : (t,x) ∈ window a b := ⟨ht, mem_univ _⟩
  have hd := restrict_deriv hab hs hz ((Framed.regular B.smooth_g (t,x)
    ⟨hs ht, mem_univ _⟩).differentiableWithinAt (by simp))
  ext i j
  have h₁ := Coulomb.Leaf.second_eq (restrict B hab hs) ⟨t, ht⟩ x (axis i) (axis j)
  have h₂ := B.slabMetric.shape_pair (p := (t,x)) ⟨hs ht, mem_univ _⟩ (0,axis i) (axis j)
  rw [mul_zero, add_zero] at h₂
  refine (Coulomb.Leaf.secondArray_apply (restrict B hab hs) ⟨t, ht⟩ x i j).trans (h₁.trans ?_)
  refine Eq.trans ?_ (B.k_pair (t,x) (axis i) (axis j)).symm
  refine congrArg Neg.neg (Eq.trans ?_ h₂.symm)
  exact congrArg (fun L : ChartPoint →L[ℝ] Chart.Form X => 1/2 * (B.n (t,x))⁻¹ *
    L (1,0) (axis i) (axis j)) hd

end Restriction

/-! ### The inputs of the Fermi lemma -/

section Fermi

variable {S a b : ℝ} {B : Framed S} (C : Collar B a b) (hab : a < b) (hs : Icc a b ⊆ Icc 0 S)

theorem collar_paths : ProductPaths (restrict B hab hs) a b C.P C.c where
  lt := hab
  carrier := rfl
  one_le := C.one_le
  pos := C.c_pos
  comparable r x v := C.comparable r.val r.property x v
  lapse := C.lapse
  bounded_metric r := (C.bounded_metric r).congr fun t _ =>
    funext fun x => restrict_array hab hs t x
  bounded_inverse r := (C.bounded_inverse r).congr fun t _ =>
    funext fun x => congrArg (·⁻¹) (restrict_array hab hs t x)
  bounded_lapse := C.bounded_lapse
  bounded_reciprocal := C.bounded_reciprocal
  metric_path r := (C.metric_path r).congr fun _ _ =>
    congrArg classicalGradient (funext fun x => restrict_array hab hs _ x)
  lapse_path := C.lapse_path
  second_path r := (C.second_path r).congr fun _ ht =>
    funext fun x => restrict_second hab hs ht x

/-- The logarithm has slices in `L⁶`. -/
theorem angle_six {t : ℝ} (ht : t ∈ Icc a b) : MemLp (fun x : X => C.φ (t,x)) 6 volume :=
  matrix_memLp fun i k => by
    obtain ⟨Φ, -, he⟩ := C.angle_elliptic i k
    exact (Lp.memLp (Φ t).value).ae_eq (he t ht)

include hab in
theorem angle_smooth : ChartSmooth (window a b) C.φ := (smooth_iff hab).mpr C.smooth_φ

/-- The coefficients of the Fermi frame solve the Fermi equation of the shorter product. -/
theorem collar_fermi (i : Fin 3) :
    Coulomb.Leaf.Fermi (restrict B hab hs) (Coulomb.Leaf.lift (C.F i)) := by
  have hF : Slab.Smooth (Time.Domain.closedInterval hab).carrier (C.F i) :=
    window_slab ((smooth_iff hab).mpr (C.smooth_F i))
  refine (Coulomb.Leaf.fermi_lift _ hF).mpr fun r x => ?_
  have hr : r.val ∈ Icc a b := r.property
  have hz : (r.val,x) ∈ window a b := ⟨hr, mem_univ _⟩
  have h₁ := Coulomb.Leaf.derivative_T (restrict B hab hs) r x hF (Coulomb.Leaf.dι_lift (C.F i))
  have h₂ := SlabMetric.connection (P := restrict B hab hs) (Coulomb.Leaf.spatial_slab hF)
    (Coulomb.Leaf.dι_lift (C.F i)) (slice r x) (Coulomb.Leaf.T (restrict B hab hs) (slice r x))
  have hT : dι (slice r x) (Coulomb.Leaf.T (restrict B hab hs) (slice r x)) = B.T (r.val,x) :=
    (restrict B hab hs).normal_eq (slice r x)
  rw [hT] at h₂
  have h := congrArg Prod.snd ((h₁.symm.trans h₂).trans
    ((restrict_cov hab hs hz _ _).trans (C.fermi _ hz i)))
  have hn : (B.n (r.val,x))⁻¹ ≠ 0 := inv_ne_zero (B.n_pos ⟨hs hr, mem_univ _⟩).ne'
  simp only [Prod.snd_add, Prod.smul_snd] at h
  have h₀ : ((restrict B hab hs).T (r.val,x)).2 = 0 := rfl
  have h₀' : (B.T (r.val,x)).2 = 0 := rfl
  rw [h₀, h₀', smul_zero, smul_zero, add_zero] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hn)

/-- The collar data are a rotated Fermi frame of the shorter product. -/
theorem collar_frame :
    RotatedFrame (restrict B hab hs) a b C.F C.φ fun i z => (B.e i.succ z).2 where
  smooth_frame i := window_slab ((smooth_iff hab).mpr (C.smooth_F i))
  fermi := collar_fermi C hab hs
  initial x := C.orthonormal (a,x) ⟨left_mem_Icc.mpr hab.le, mem_univ _⟩
  smooth_angle := window_slab (angle_smooth C hab)
  skew := C.skew
  frame_path := C.frame_path
  angle_path := C.angle_path
  angle_elliptic := elliptic_path hab.le (fun _ ht => slice_smooth (angle_smooth C hab) ht)
    (fun _ ht => angle_six C ht) (C.angle_path 1)
  rotation z hz j := by
    rw [C.rotation z hz j, Prod.snd_sum]
    rfl

/-! ### The classes on one member -/

include hab hs in
theorem metric_inverse {z : ChartPoint} (hz : z ∈ window a b) :
    metricArray B z.1 z.2 * (metricArray B z.1 z.2)⁻¹ = 1 ∧
      (metricArray B z.1 z.2)⁻¹ * metricArray B z.1 z.2 = 1 := by
  have h := Coulomb.Leaf.array_det (restrict B hab hs) ⟨z.1, hz.1⟩ z.2
  rw [restrict_array] at h
  have hu : IsUnit (metricArray B z.1 z.2).det := isUnit_iff_ne_zero.mpr h.ne'
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

include C hab hs in
/-- The metric and the lapse with their inverses and the frame matrix are in `ℬ`, and the second
form and the curvature are in `ℋ`. -/
theorem collar_classes :
    ClassB a b (fun z => metricArray B z.1 z.2) ∧
    ClassB a b (fun z => (metricArray B z.1 z.2)⁻¹) ∧
    ClassB a b B.n ∧ ClassB a b (fun z => (B.n z)⁻¹) ∧
    ClassB a b (fun z => frameArray B z.1 z.2) ∧
    ClassH a b (fun z => secondArray B z.1 z.2) ∧
    ClassH a b (fun z => curvatureArray B z.1 z.2) := by
  have hw : window a b ⊆ window 0 S := prod_mono_left hs
  have hG : ClassB a b fun z => metricArray B z.1 z.2 :=
    ⟨ClassC.of_paths hab C.bounded_metric,
      smooth_gradient hab ((smooth_metric B).mono hw), C.metric_path⟩
  have hn : ClassB a b B.n := ⟨ClassC.of_paths hab C.bounded_lapse,
    smooth_gradient hab (B.smooth_n.mono hw), C.lapse_path⟩
  have hP := collar_paths C hab hs
  have hF := collar_frame C hab hs
  refine ⟨hG, ?_, hn, ?_, ⟨⟨(smooth_frame B).mono hw, hF.rotated_bounded hP⟩,
    smooth_gradient hab ((smooth_frame B).mono hw), hF.rotated_gradient hP⟩,
    ⟨(smooth_second B).mono hw, C.second_path⟩, (smooth_curvature B).mono hw, C.curvature_path⟩
  · refine ClassB.reciprocal product product (c := 1) hG (ClassC.of_paths hab C.bounded_inverse)
      (fun z hz => (metric_inverse hab hs hz).1) fun z hz w => ?_
    change (metricArray B z.1 z.2)⁻¹ * (metricArray B z.1 z.2 * w) = w
    rw [← mul_assoc, (metric_inverse hab hs hz).2, one_mul]
  · have h₀ (z : ChartPoint) (hz : z ∈ window a b) : B.n z ≠ 0 := (B.n_pos (hw hz)).ne'
    refine ClassB.reciprocal (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (c := 1)
      hn (ClassC.of_paths hab C.bounded_reciprocal) (fun z hz => mul_inv_cancel₀ (h₀ z hz))
      fun z hz w => inv_mul_cancel_left₀ (h₀ z hz) w

include C hab hs in
/-- The slices of `Ẋ` are in `L⁶`, by `Ẋ = n g⁻¹kX + F d exp(φ)[φ̇]`. -/
theorem collar_velocity {t : ℝ} (ht : t ∈ Icc a b) : MemLp (fun x : X =>
    timeDerivative a b (fun z => frameArray B z.1 z.2) (t,x)) 6 volume := by
  obtain ⟨-, hi, hn, -, hX, hk, -⟩ := collar_classes C hab hs
  have hP := collar_paths C hab hs
  have hF := collar_frame C hab hs
  have hφ : ClassN a b C.φ :=
    ClassN.of_gradient hab (angle_smooth C hab) (fun _ h => angle_six C h) C.angle_path
  let K (z : ChartPoint) : Mat₃ := B.n z • ((metricArray B z.1 z.2)⁻¹ * secondArray B z.1 z.2)
  have hK : ClassH a b fun z => K z * frameArray B z.1 z.2 :=
    ClassH.apply₂ product.flip hX.bounded (ClassH.apply₂ (ContinuousLinearMap.lsmul ℝ ℝ) hn.bounded
      (ClassH.apply₂ product hi.bounded hk))
  let F (z : ChartPoint) : Mat₃ := Coulomb.frameArray fun i => C.F i z
  let Q (z : ChartPoint) : Mat₃ :=
    F z * fderiv ℝ (NormedSpace.exp : Mat₃ → Mat₃) (C.φ z) (timeDerivative a b C.φ z)
  have hd (x : X) : timeDerivative a b (fun z => frameArray B z.1 z.2) (t,x) =
      K (t,x) * frameArray B t x + Q (t,x) := by
    have h₁ := hF.equation hP ht x
    have h₂ := ((Elliptic.Gauge.exp_smooth.differentiable (by simp)) (C.φ (t,x))).hasFDerivAt
      |>.comp_hasDerivWithinAt t (time_derivative hab (angle_smooth C hab) ht x)
    have h₃ := h₁.mul h₂
    have he : EqOn (fun r => frameArray B r x) (fun r => F (r,x) * NormedSpace.exp (C.φ (r,x)))
        (Icc a b) := fun r hr => hF.rotated_array hP hr x
    refine ((h₃.congr he (he ht)).derivWithin (uniqueDiffOn_Icc hab t ht)).trans ?_
    have hc : Coulomb.Leaf.coefficient (restrict B hab hs) t x = K (t,x) := by
      rw [Coulomb.Leaf.coefficient, restrict_array, restrict_second hab hs ht]
      rfl
    rw [hc, mul_assoc]
    exact congrArg (K (t,x) * · + Q (t,x)) (he ht).symm
  have hQ : MemLp (fun x : X => Q (t,x)) 6 volume := by
    have hFC : ClassC a b F := ClassC.of_paths hab (hF.frame_bounded hP)
    obtain ⟨C₁, h₁⟩ := hFC.bound ht
    obtain ⟨C₂, h₂⟩ := hφ.bounded.bound ht
    obtain ⟨C₃, h₃⟩ := derivative_bound (E := Mat₃) (F := Mat₃) Elliptic.Gauge.exp_smooth C₂
    have hm : AEStronglyMeasurable (fun x : X => Q (t,x)) volume := by
      have he : (fun x : X => Q (t,x)) = fun x =>
          timeDerivative a b (fun z => frameArray B z.1 z.2) (t,x) -
            K (t,x) * frameArray B t x := funext fun x => by rw [hd x, add_sub_cancel_left]
      rw [he]
      exact slice_measurable ((hX.bounded.time hab).smooth.sub hK.smooth) ht
    refine ((hφ.time hab).six t ht).of_le_mul (c := C₁ * C₃) hm (.of_forall fun x => ?_)
    have h₀ : 0 ≤ C₁ := (norm_nonneg _).trans (h₁ x)
    calc ‖Q (t,x)‖ ≤ ‖F (t,x)‖ * ‖fderiv ℝ (NormedSpace.exp : Mat₃ → Mat₃) (C.φ (t,x))
          (timeDerivative a b C.φ (t,x))‖ := norm_mul_le _ _
      _ ≤ C₁ * (C₃ * ‖timeDerivative a b C.φ (t,x)‖) :=
        mul_le_mul (h₁ x) (h₃ _ _ (h₂ x)) (norm_nonneg _) h₀
      _ = _ := (mul_assoc _ _ _).symm
  rw [show (fun x : X => timeDerivative a b (fun z => frameArray B z.1 z.2) (t,x)) =
    fun x => K (t,x) * frameArray B t x + Q (t,x) from funext hd]
  exact ((hK.toN hab).six t ht).add hQ

end Fermi

end Curvature.LowReference
