import Curvature.Initial.RowHolder
import Curvature.ProductSlab.Atoms.Represented
import Curvature.ProductSlab.FixedConnection.Curl
import Curvature.Recovery.ArrayDual.Fields
import Curvature.Recovery.ArrayDual.Maps

/-!
# The compact test supremum on the leaves of a framed product

For Corollary `st:improve2B:fixed:connection`. The scalar-label compact test supremum of a smooth
array on the leaves of a framed normal product is the one of Lemma `st:fd171-2:array-dual`, and it
is Borel in time. A simultaneous majorant of a null form for complex tests bounds the supremum of
the real null form. A function that is bounded by a product XY is bounded in the gradient dual by
`K‖X‖₃‖Y‖₂`, by Hölder's inequality and the Sobolev inequality of the atom data.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Initial (RowHolder.extended)
open Recovery.ArrayDual
open Restart.Completed (length leafVolume)
open Sobolev.Homogeneous (Test)
open Wave (Point)
open Wave.Normal

/-- A continuous function on the closed slab in the product of the time interval and the leaf. -/
theorem slab_uncurry {S : ℝ} {W : Type*} [TopologicalSpace W] {f : Point 3 → W}
    (hf : ContinuousOn f (strip 0 S)) : Continuous fun z : Icc 0 S × Space => f (z.1.val,z.2) :=
  hf.comp_continuous (f := fun z : Icc 0 S × Space => ((z.1.val,z.2) : Point 3))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun z => ⟨z.1.property,mem_univ _⟩

namespace Product

variable {S : ℝ} (P : Product S) {κ : Type*} [Fintype κ] {t : ℝ}

/-- The compact test supremum `‖Z(t)‖_{*,t}` of a finite array Z of scalars on the leaf at the time
t, over the compact smooth tests Ψ with real components, one for each label, and `‖dΨ‖_{2,t} ≤ 1`.
The length of dΨ is the Euclidean one over all labels. -/
def arrayDual (Z : κ → Point 3 → ℝ) (t : ℝ) : ℝ≥0∞ :=
  dualNorm (fun x => P.leaf (t,x)) fun x => WithLp.toLp 2 fun a => Z a (t,x)

/-- The leaf metric at a time of the closed interval. -/
def leafMetric (ht : t ∈ Icc 0 S) : LeafMetric where
  G x := P.leaf (t,x)
  continuous := slice_continuous P.leaf_smooth.continuousOn ht
  positive x := P.leaf_positive ⟨ht,mem_univ x⟩

/-- The supremum is the one of Lemma `st:fd171-2:array-dual` for every smooth family of metrics on
the slab which has the leaf metrics of P. -/
theorem arrayDual_fields {B : Optical.Lapse.Fields S} (H : B.MetricFamily) (ht : t ∈ Icc 0 S)
    (h : ∀ x : Space, B.g (t,x) = P.leaf (t,x)) (Z : κ → Point 3 → ℝ) :
    B.arrayDual t Z = P.arrayDual Z t := by
  rw [H.arrayDual_eq ht,arrayDual]
  exact congrArg (fun G => dualNorm G fun x : Space => WithLp.toLp 2 fun a => Z a (t,x)) (funext h)

/-- The supremum of a continuous array is Borel in time. -/
theorem arrayDual_measurable {Z : κ → Point 3 → ℝ} (hZ : ∀ a, ContinuousOn (Z a) (strip 0 S)) :
    Measurable fun t : Icc 0 S => P.arrayDual Z t := by
  exact dualNorm_measurable (T := Icc 0 S) (G := fun t x => P.leaf (t.val,x))
    (Z := fun (t : Icc 0 S) x => WithLp.toLp 2 fun a => Z a (t.val,x))
    (slab_uncurry P.leaf_smooth.continuousOn) (fun t x => P.leaf_positive ⟨t.property,mem_univ x⟩)
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => slab_uncurry (hZ a)))

theorem arrayDual_aemeasurable {Z : κ → Point 3 → ℝ} (hZ : ∀ a, ContinuousOn (Z a) (strip 0 S)) :
    AEMeasurable (P.arrayDual Z) (volume.restrict (Icc 0 S)) :=
  (aemeasurable_restrict_iff_comap_subtype measurableSet_Icc).mpr
    (P.arrayDual_measurable hZ).aemeasurable

/-- The supremum of an array is at most the sum of the suprema of its entries. -/
theorem arrayDual_le_sum (ht : t ∈ Icc 0 S) {Z : κ → Point 3 → ℝ}
    (hZ : ∀ a, ContinuousOn (Z a) (strip 0 S)) :
    P.arrayDual Z t ≤ ∑ a, dualNorm (fun x => P.leaf (t,x)) fun x => Z a (t,x) :=
  dualNorm_le_sum (P.leafMetric ht) (fun x => WithLp.toLp 2 fun a => Z a (t,x))
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => slice_continuous (hZ a) ht))

/-- The gradient size of a real test is the one of its complexification. -/
theorem testNorm_leaf (ht : t ∈ Icc 0 S) (φ : Test ℝ) : testNorm (fun x => P.leaf (t,x)) φ =
    P.sliceNorm 2 (P.grad fun p => ((φ p.2 : ℝ) : ℂ)) t := by
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  have hp : ((t,x) : Point 3) ∈ strip 0 S := ⟨ht,mem_univ x⟩
  have hs : ContDiffOn ℝ ∞ (fun p : Point 3 => φ p.2) (strip 0 S) :=
    (φ.contDiff.comp contDiff_snd).contDiffOn
  rw [grad_complex hp hs,P.norm_grad hp,Real.norm_of_nonneg (length_nonneg _ _)]

end Product

section Duals

private theorem inv_six : (6/5:ℝ≥0∞)⁻¹ + 6⁻¹ = 1⁻¹ := by
  rw [ENNReal.inv_div (.inl (by norm_num)) (.inl (by norm_num)),← ENNReal.toReal_eq_toReal_iff'
    (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

private theorem inv_three : (3:ℝ≥0∞)⁻¹ + 2⁻¹ = (6/5)⁻¹ := by
  rw [ENNReal.inv_div (.inl (by norm_num)) (.inl (by norm_num)),← ENNReal.toReal_eq_toReal_iff'
    (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

variable {S : ℝ} {P : Product S} {t : ℝ} (ht : t ∈ Icc 0 S)

include ht

/-- A majorant of a null form for complex tests bounds the dual norm of the real null form. -/
theorem dual_le_of_form {x y : Fin 3 → Point 3 → ℝ} (i j : Fin 3) {H : ℝ}
    (h : ∀ v : Space → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ‖∫ z, nullForm (fun m p => ((x m p : ℝ) : ℂ)) (fun m p => ((y m p : ℝ) : ℂ)) i j (t,z) * v z
        ∂P.μ t‖ₑ ≤ ENNReal.ofReal H * P.sliceNorm 2 (P.grad fun p => v p.2) t) :
    dualNorm (fun z => P.leaf (t,z)) (fun z => nullForm x y i j (t,z)) ≤ ENNReal.ofReal H := by
  refine (dualNorm_le_iff (P.leafMetric ht)).mpr fun φ => ?_
  have hφ := h (fun z => ((φ z : ℝ) : ℂ)) (Complex.ofRealCLM.contDiff.comp φ.contDiff)
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero)
  refine le_of_eq_of_le ?_ (hφ.trans_eq (congrArg (_ * ·) (P.testNorm_leaf ht φ).symm))
  have he : (fun z => nullForm (fun m p => ((x m p : ℝ) : ℂ)) (fun m p => ((y m p : ℝ) : ℂ)) i j
      (t,z) * ((φ z : ℝ) : ℂ)) = fun z => ((⟪nullForm x y i j (t,z),φ z⟫ : ℝ) : ℂ) := by
    funext z
    have hz : nullForm (fun m p => ((x m p : ℝ) : ℂ)) (fun m p => ((y m p : ℝ) : ℂ)) i j (t,z) =
        ((nullForm x y i j (t,z) : ℝ) : ℂ) := (nullForm_ofReal (𝕜 := ℂ) i j x y (t,z)).symm
    rw [hz,← Complex.ofReal_mul]
    exact congrArg _ (mul_comm _ _)
  rw [he,integral_complex_ofReal]
  exact (Real.enorm_eq_ofReal_abs _).symm.trans
    (enorm_eq_iff_norm_eq.mpr (Complex.norm_real _)).symm

/-- A function which is bounded by `cXY` has dual norm at most `cK‖X‖₃‖Y‖₂`. -/
theorem dual_le_of_product {ψ : Partition} {A : Point 3 → Entries} {K : ℝ}
    (hE : P.Estimates ψ A K) {G X Y : Space → ℝ} (hG : Continuous G) (hX : Continuous X)
    (hY : Continuous Y) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, |G x| ≤ c * (X x * Y x)) :
    dualNorm (fun z => P.leaf (t,z)) G ≤
      ENNReal.ofReal c * (eLpNorm X 3 (P.μ t) * eLpNorm Y 2 (P.μ t)) * ENNReal.ofReal K := by
  refine (dualNorm_le_iff (P.leafMetric ht)).mpr fun φ => ?_
  have hφ : eLpNorm φ 6 (P.μ t) ≤
      ENNReal.ofReal K * testNorm (fun x => P.leaf (t,x)) φ := by
    refine le_of_eq_of_le ?_ ((hE.sobolev t ht (fun z => ((φ z : ℝ) : ℂ))
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)
        (φ.hasCompactSupport.comp_left Complex.ofReal_zero)).trans_eq
          (congrArg (_ * ·) (P.testNorm_leaf ht φ).symm))
    exact eLpNorm_congr_norm_ae (.of_forall fun x => (Complex.norm_real _).symm)
  have h₁ : eLpNorm G (6/5) (P.μ t) ≤
      ENNReal.ofReal c * (eLpNorm X 3 (P.μ t) * eLpNorm Y 2 (P.μ t)) := by
    refine (RowHolder.extended inv_three (f := fun x => c * X x) (g := Y)
      (hX.const_mul c).aestronglyMeasurable hY.aestronglyMeasurable (.of_forall fun x => ?_)).trans
        (le_of_eq ?_)
    · rw [← norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc]
      exact (h x).trans (le_abs_self _)
    · rw [← mul_assoc]
      refine congrArg (· * _) ((eLpNorm_const_smul c X 3 (P.μ t)).trans ?_)
      rw [Real.enorm_eq_ofReal hc]
  have h₂ : eLpNorm (fun x => ⟪G x,φ x⟫) 1 (P.μ t) ≤
      eLpNorm G (6/5) (P.μ t) * eLpNorm φ 6 (P.μ t) :=
    RowHolder.extended inv_six hG.aestronglyMeasurable φ.contDiff.continuous.aestronglyMeasurable
      (.of_forall fun x => norm_inner_le_norm _ _)
  calc ENNReal.ofReal |action (P.leafMetric ht).G G φ|
      = ‖∫ x, ⟪G x,φ x⟫ ∂P.μ t‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
    _ ≤ eLpNorm (fun x => ⟪G x,φ x⟫) 1 (P.μ t) := by
      rw [eLpNorm_one_eq_lintegral_enorm]
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ _ := h₂.trans (mul_le_mul' h₁ hφ)
    _ = _ := (mul_assoc _ _ _).symm

end Duals

end Curvature.ProductSlab.FixedPhase
