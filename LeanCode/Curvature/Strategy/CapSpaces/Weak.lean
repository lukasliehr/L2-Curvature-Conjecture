import Curvature.Restart.Completed.Spaces.Slice
import Curvature.Sobolev.ComplexTests

/-!
# Weak differentials and Hessians on a leaf with any scalar field

Part 7, for `st:fd039-1:cap-spaces`. A smooth Riemannian metric on `ℝ³` is given. The weak
differential of a scalar and its Hessian `∂_i∂_jv - Γ^a_{ij}∂_av` are defined by Cartesian
distributions, for real and complex values at once. Both are unique almost everywhere, additive,
and compatible with every real linear map of the values. This covers scalar multiples, the inclusion
of the real numbers and the real part.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section

namespace Curvature.Strategy.CapSpaces

open Chart (Form christoffel)
open Sobolev (Domain axis Gradient HasWeakDeriv)
open Restart.Completed

local notation "X" => Domain 3

/-- A smooth Riemannian metric on `ℝ³`. -/
structure LeafMetric where
  /-- The forms on the tangent spaces. -/
  form : X → Form X
  smooth : ContDiff ℝ ∞ form
  positive : ∀ x, Positive (form x)

namespace LeafMetric

/-- The Euclidean metric. -/
def euclid : LeafMetric where
  form _ := innerSL ℝ
  smooth := contDiff_const
  positive _ := ⟨fun u v => real_inner_comm v u,fun _ h => real_inner_self_pos.mpr h⟩

variable (G : LeafMetric)

/-- The measure `dμ = √det g dx`. -/
def measure : Measure X := leafVolume G.form

theorem measure_ac : G.measure ≪ volume := leafVolume_ac

theorem positiveOn : IsPositiveOn G.form (univ : Set X) :=
  isPositiveOn_of isOpen_univ G.smooth.contDiffOn (fun x _ => (G.positive x).symm)
    fun x _ => (G.positive x).pos

theorem inv_continuous (i j : Fin 3) : Continuous fun x => inv (G.form x) i j :=
  continuousOn_univ.mp (smooth_inv G.positiveOn.toIsMetricOn i j).continuousOn

theorem christoffel_continuous : Continuous (christoffel G.form) :=
  continuousOn_univ.mp G.positiveOn.smooth_christoffel.continuousOn

end LeafMetric

variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] {G : LeafMetric} {v w : X → 𝕜}
    {p q : X → X →L[ℝ] 𝕜} {A C : X → X →L[ℝ] X →L[ℝ] 𝕜}

section Almost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weak_unique [CompleteSpace E] {vs : List X} {f g h : X → E}
    (hg : HasWeakDeriv volume ⊤ vs f g) (hh : HasWeakDeriv volume ⊤ vs f h) : g =ᵐ[volume] h := by
  have := hg.unique hh
  rwa [Opens.coe_top,Measure.restrict_univ] at this

theorem weak_congr {vs : List X} {f f' g g' : X → E} (h : HasWeakDeriv volume ⊤ vs f g)
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') : HasWeakDeriv volume ⊤ vs f' g' :=
  h.congr (ae_restrict_of_ae hf) (ae_restrict_of_ae hg)

theorem weak_measurable' {vs : List X} {f g : X → E} (h : HasWeakDeriv volume ⊤ vs f g) :
    AEStronglyMeasurable g volume := by
  have ht := h.target
  rw [Opens.coe_top,locallyIntegrableOn_univ] at ht
  exact ht.aestronglyMeasurable

/-- Covector fields with the same entries. -/
theorem covector_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : X → X →L[ℝ] E} (h : ∀ i, (fun x => p x (axis i)) =ᵐ[volume] fun x => q x (axis i)) :
    p =ᵐ[volume] q := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  refine ContinuousLinearMap.ext fun u => ?_
  rw [apply_eq_sum (p x),apply_eq_sum (q x)]
  exact Finset.sum_congr rfl fun i _ => by rw [hx i]

/-- A covector field is measurable when its entries are. -/
theorem covector_measurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : X → X →L[ℝ] E} (h : ∀ i, AEStronglyMeasurable (fun x => p x (axis i)) volume) :
    AEStronglyMeasurable p volume := by
  have hm : AEStronglyMeasurable (fun x => ∑ i : Fin 3, ContinuousLinearMap.smulRightL ℝ X E
      (EuclideanSpace.proj i) (p x (axis i))) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable (h i)
  refine hm.congr (.of_forall fun x => ContinuousLinearMap.ext fun u => ?_)
  rw [apply_eq_sum (p x)]
  simp

end Almost

section Differential

/-- `p` is the weak differential of `v` in Cartesian coordinates. -/
def HasDifferential (v : X → 𝕜) (p : X → X →L[ℝ] 𝕜) : Prop :=
  ∀ i, HasWeakDeriv volume ⊤ [axis i] v fun x => p x (axis i)

/-- `A` is the Hessian `A_{ij} = ∂_ip_j - Γ^a_{ij}p_a` of a scalar with weak differential `p`, in
the sense of Cartesian distributions. -/
def HasHessian (G : LeafMetric) (p : X → X →L[ℝ] 𝕜) (A : X → X →L[ℝ] X →L[ℝ] 𝕜) : Prop :=
  ∀ i j, HasWeakDeriv volume ⊤ [axis i] (fun x => p x (axis j))
    fun x => A x (axis i) (axis j) + p x (christoffel G.form x (axis i) (axis j))

namespace HasDifferential

theorem unique (hp : HasDifferential v p) (hq : HasDifferential v q) : p =ᵐ[volume] q :=
  covector_ext fun i => weak_unique (hp i) (hq i)

theorem congr (hp : HasDifferential v p) (h : v =ᵐ[volume] w) (hq : p =ᵐ[volume] q) :
    HasDifferential w q :=
  fun i => weak_congr (hp i) h (hq.mono fun x hx => by simp only [hx])

theorem measurable (hp : HasDifferential v p) : AEStronglyMeasurable p volume :=
  covector_measurable fun i => weak_measurable' (hp i)

theorem zero : HasDifferential (0 : X → 𝕜) 0 := fun i => by
  have h := HasWeakDeriv.smul (E := 𝕜) (t := 0) (Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume)
    (Ω := ⊤) (f := fun _ : X => (0:𝕜)) contDiffOn_const (axis i))
  exact weak_congr h (.of_forall fun x => zero_smul _ _) (.of_forall fun x => zero_smul _ _)

theorem add (hp : HasDifferential v p) (hq : HasDifferential w q) :
    HasDifferential (v + w) (p + q) := fun i => (hp i).add (hq i)

/-- A real linear map of the values commutes with the weak differential. -/
theorem comp (hp : HasDifferential v p) (T : 𝕜 →L[ℝ] 𝕜') :
    HasDifferential (T ∘ v) fun x => T.comp (p x) := fun i => (hp i).postcomp T

end HasDifferential

namespace HasHessian

theorem congr (h : HasHessian G p A) (hp : p =ᵐ[volume] q) (hA : A =ᵐ[volume] C) :
    HasHessian G q C := fun i j =>
  weak_congr (h i j) (hp.mono fun x hx => by simp only [hx])
    (by filter_upwards [hp,hA] with x hx hy; rw [hx,hy])

theorem unique (hA : HasHessian G p A) (hC : HasHessian G p C) : A =ᵐ[volume] C :=
  covector_ext fun i => covector_ext fun j =>
    (weak_unique (hA i j) (hC i j)).mono fun _ hx => add_right_cancel hx

theorem measurable (hA : HasHessian G p A) (hp : AEStronglyMeasurable p volume) :
    AEStronglyMeasurable A volume := by
  refine covector_measurable fun i => covector_measurable fun j => ?_
  have hc : AEStronglyMeasurable (fun x => p x (christoffel G.form x (axis i) (axis j))) volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hp.prodMk ((G.christoffel_continuous.clm_apply continuous_const).clm_apply
        continuous_const).aestronglyMeasurable)
  exact ((weak_measurable' (hA i j)).sub hc).congr (.of_forall fun x => add_sub_cancel_right _ _)

theorem add (hA : HasHessian G p A) (hC : HasHessian G q C) : HasHessian G (p + q) (A + C) :=
  fun i j => weak_congr ((hA i j).add (hC i j)) .rfl (.of_forall fun _ => add_add_add_comm _ _ _ _)

/-- A real linear map of the values commutes with the Hessian, whose coefficients are real. -/
theorem comp (hA : HasHessian G p A) (T : 𝕜 →L[ℝ] 𝕜') : HasHessian G (fun x => T.comp (p x))
    fun x => (ContinuousLinearMap.compL ℝ X 𝕜 𝕜' T).comp (A x) := fun i j =>
  weak_congr ((hA i j).postcomp T) .rfl (.of_forall fun _ => map_add T _ _)

/-- The Hessians for two metrics differ by the connection terms. -/
theorem change (hA : HasHessian G p A) (G' : LeafMetric) :
    HasHessian G' p fun x => A x + conn G.form p x - conn G'.form p x := fun i j =>
  weak_congr (hA i j) .rfl (.of_forall fun x => (sub_add_cancel
    (A x (axis i) (axis j) + p x (christoffel G.form x (axis i) (axis j)))
      (p x (christoffel G'.form x (axis i) (axis j)))).symm)

end HasHessian

end Differential

section Lengths

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {B : Form X}

theorem norm_length (B : Form X) (U : X →L[ℝ] E) : ‖length B U‖ = length B U :=
  Real.norm_of_nonneg (Real.sqrt_nonneg _)

theorem norm_length₂ (B : Form X) (U : X →L[ℝ] X →L[ℝ] E) : ‖length₂ B U‖ = length₂ B U :=
  Real.norm_of_nonneg (Real.sqrt_nonneg _)

/-- A bound of all values of a covector bounds its length. -/
theorem length_mono (hB : Positive B) {U : X →L[ℝ] E} {W : X →L[ℝ] E'} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ u, ‖U u‖ ≤ k * ‖W u‖) : length B U ≤ k * length B W := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  rw [length_values hb,length_values hb]
  refine le_of_sq_le_sq ?_ (mul_nonneg hk (norm_nonneg _))
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h (b a)) 2

/-- The same comparison for tensors of rank two. -/
theorem length₂_mono (hB : Positive B) {U : X →L[ℝ] X →L[ℝ] E} {W : X →L[ℝ] X →L[ℝ] E'} {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ u u', ‖U u u'‖ ≤ k * ‖W u u'‖) : length₂ B U ≤ k * length₂ B W := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  rw [length₂,length₂,← Real.sqrt_sq hk,← Real.sqrt_mul (sq_nonneg k),pair₂_frame hb,
    pair₂_frame hb,Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  rw [← hB.length_sq,← hB.length_sq,← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (length_mono hB hk (h (b a))) 2

theorem length₂_add_le (hB : Positive B) (U W : X →L[ℝ] X →L[ℝ] E) :
    length₂ B (U + W) ≤ length₂ B U + length₂ B W := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  have he (U : X →L[ℝ] X →L[ℝ] E) :
      length₂ B U = ‖(WithLp.toLp 2 fun a => length B (U (b a)) : EuclideanSpace ℝ (Fin 3))‖ := by
    rw [length₂,pair₂_frame hb,EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
    rw [← hB.length_sq,Real.norm_eq_abs,sq_abs]
  rw [he,he,he]
  refine le_trans ?_ (norm_add_le _ _)
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  change ‖length B ((U + W) (b a))‖ ≤ ‖length B (U (b a)) + length B (W (b a))‖
  rw [norm_length]
  exact (hB.length_add_le _ _).trans (le_abs_self _)

theorem length_measurable (G : LeafMetric) {p : X → X →L[ℝ] E}
    (hp : AEStronglyMeasurable p volume) :
    AEStronglyMeasurable (fun x => length (G.form x) (p x)) volume := by
  refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  exact (G.inv_continuous i j).aestronglyMeasurable.mul
    ((hp.apply_continuousLinearMap (axis i)).inner (hp.apply_continuousLinearMap (axis j)))

theorem length₂_measurable (G : LeafMetric) {A : X → X →L[ℝ] X →L[ℝ] E}
    (hA : AEStronglyMeasurable A volume) :
    AEStronglyMeasurable (fun x => length₂ (G.form x) (A x)) volume := by
  refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun c _ =>
      (G.inv_continuous a c).aestronglyMeasurable.mul ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  exact (G.inv_continuous i j).aestronglyMeasurable.mul
    (((hA.apply_continuousLinearMap (axis a)).apply_continuousLinearMap (axis i)).inner
      ((hA.apply_continuousLinearMap (axis c)).apply_continuousLinearMap (axis j)))

end Lengths

end Curvature.Strategy.CapSpaces
