import Curvature.Exterior.ProductNorms
import Curvature.Extension.Reference.Dilated
import Curvature.Strategy.Framed.Prefix

/-!
# Normal prefix records from a signed cap

Lemma `st:fd180-3:prefix-record`. The initial cap of a maximal vacuum product is the signed
dilation of a joined pair of the extension theorem. With the low lapse and curvature bounds the
Cartesian fields of the product form a normal prefix in the sense of `st:fm094-1:prefix-input`. The
envelope is the one of the dilated cap. The parameters depend on the extension choices only.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Extension.Classical

section Isometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F]

private theorem directional_iterated {v : X → E} (l : List X)
    (hv : ContDiff ℝ (1 + l.length : ℕ) v) (x : X) :
    Sobolev.directional l v x = iteratedFDeriv ℝ l.length v x l.get := by
  have he := Sobolev.directional_eq_iteratedFDeriv isOpen_univ
    (hv.of_le (Nat.cast_le.mpr (Nat.le_add_left _ _))).contDiffOn le_rfl l.get (mem_univ x)
  rwa [List.ofFn_get] at he

/-- The annular norm is invariant under a linear isometry of the values. -/
theorem holderNorm_isometry (L : E →ₗᵢ[ℝ] F) (K : Set X) (m : ℕ) (α : ℝ) {u : X → E}
    (hu : ContDiff ℝ ∞ u) : holderNorm K m α (fun x => L (u x)) = holderNorm K m α u := by
  have hd (l : List X) : Sobolev.directional l (fun x => L (u x)) =
      fun x => L (Sobolev.directional l u x) := by
    have hs : ContDiff ℝ (1 + l.length : ℕ) u :=
      hu.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
    have ht : ContDiff ℝ (1 + l.length : ℕ) fun x => L (u x) :=
      L.toContinuousLinearMap.contDiff.comp hs
    funext x
    rw [directional_iterated l ht,directional_iterated l hs]
    exact congrArg (fun M => M l.get) (L.toContinuousLinearMap.iteratedFDeriv_comp_left
      hs.contDiffAt (Nat.cast_le.mpr (Nat.le_add_left _ _)))
  have he (β : Weighted.Index) :
      classicalPartial β (fun x => L (u x)) = fun x => L (classicalPartial β u x) := hd _
  have hs (x y : E) : ‖L x - L y‖ = ‖x-y‖ := by rw [← map_sub,L.norm_map]
  unfold holderNorm holderSeminorm
  simp only [he,hs,← ofReal_norm,L.norm_map]

end Isometry

open scoped Matrix.Norms.Frobenius in
/-- The entries of a symmetric array with the Frobenius norm. -/
def symEntries : Sym →ₗᵢ[ℝ] Matrix3 where
  toLinearMap := entries.toLinearMap.comp Sym.subtype
  norm_map' A := by
    change ‖entries A.val‖ = ‖A.val‖
    rw [Matrix.frobenius_norm_def,EuclideanSpace.norm_eq,Real.sqrt_eq_rpow,Fintype.sum_prod_type]
    simp only [Real.rpow_two]
    rfl

end Curvature.Extension.Classical

namespace Curvature.Optical.Lapse

open scoped Matrix.Norms.Frobenius
open Extension.Classical (Choices Setup ReferenceData matrixField)
open Extension.Classical.Final (extensionConstant)
open Harmonic (X)

/-- The exterior parameters of the prefixes: the comparison constant `2 exp 2`, the size constant
`max 1 B 3√C_ext`, the slow ratio two, the exponent α and the half annulus constants. -/
def prefixParameters {c : Choices} (S : Setup c) : Exterior.Parameters where
  Λ := prefixRatio
  K := max 1 (max prefixCost (3 * √(extensionConstant S.C_low)))
  slow := 2
  α := c.α
  jIn := 3
  A q := 1/2 * S.Cann q
  ellipticity := one_le_prefixRatio
  size := le_max_left _ _
  ratio := one_le_two
  exponent := ⟨c.α_range.1,c.α_range.2.trans (by norm_num)⟩
  inner := by norm_num [Exterior.radius]
  nonneg := fun q => mul_nonneg (by norm_num) (S.ann_pos q).le

/-- The hypotheses of `st:fd180-3:prefix-record` for a product over `[0,s]` with a signed dilated
cap: vacuum, maximality, distortion at most one, (B1) and (B3) at size m, the limit of the lapse
and its path of gradients. -/
structure Framed.SignedPrefix {c : Choices} {S : Setup c} (Z : ReferenceData S) (τ : ℝ) {s : ℝ}
    (B : Framed s) (m : ℝ) : Prop where
  sign : τ = 1 ∨ τ = -1
  time : s ≤ 1
  size : 0 < m
  vacuum : B.Vacuum
  maximal : B.Maximal
  metric : ∀ x, B.g (0,x) = RicciCoordinates.form (matrixField Z.dilatedMetric x)
  second : ∀ x, B.product.k (0,x) = RicciCoordinates.form (matrixField (Z.dilatedSecond τ) x)
  cap : 2 * Z.weightedSum ≤ ENNReal.ofReal m
  distortion : B.distortion ≤ 1
  curvature : B.mixed ⊤ 2 B.R ≤ ENNReal.ofReal m
  spatial : B.mixed ⊤ 2 B.pairs + B.mixed ⊤ 2 (B.d B.pairs) ≤ ENNReal.ofReal m
  limit : ∀ t ∈ Icc 0 s, Tendsto (fun x => B.n (t,x)) (cocompact X) (𝓝 1)
  path : B.GradientPath

namespace Framed.SignedPrefix

open Buffer (coefMatrix coefMatrix_apply quadratic_coef)
open Extension.Classical (holderNorm holderNorm_isometry symEntries shellA eSym)
open Exterior (radius radius_pos)
open Harmonic (volumeMeasure)
open Optical.AngularGeometry.NormalSlab
open Parabolic.Graph (gradientLength metricGradient)
open ReferenceLapse (tensorH1)
open Sobolev (ScalarEnergy classicalGradient)
open scoped Sobolev.Homogeneous

variable {c : Choices} {S : Setup c} {Z : ReferenceData S} {τ s m : ℝ} {B : Framed s}

theorem coef_form (A : Einstein.Mat 3) : coefMatrix (RicciCoordinates.form A) = A := by
  ext i j
  exact RicciCoordinates.form_axis A i j

/-- The gradient length does not see a sign and an additive constant. -/
theorem gradientLength_const_sub (g : Parabolic.Graph.Field) (a : ℝ) (f : X → ℝ) :
    gradientLength g (fun x => a - f x) = gradientLength g f := by
  have h (x : X) : metricGradient g (fun x => a - f x) x = -metricGradient g f x := by
    have h₁ : classicalGradient (fun x => a - f x) x = -classicalGradient f x := by
      ext j
      simp [classicalGradient,fderiv_const_sub]
    rw [metricGradient,h₁,map_neg]
    rfl
  funext x
  rw [gradientLength,h]
  simp only [map_neg,neg_apply,neg_neg]
  rfl

variable (H : B.SignedPrefix Z τ m)
include H

/-- The signed cap satisfies the initial comparison, so the low prefix lemma applies. -/
theorem low : B.LowPrefix m where
  size := H.size
  vacuum := H.vacuum
  maximal := H.maximal
  initial := fun x v => by
    have h := (Z.dilated_cap H.sign).2.2.1 x v
    rw [← coef_form (matrixField Z.dilatedMetric x),← H.metric,quadratic_coef] at h
    exact h
  distortion := H.distortion
  curvature := H.curvature
  spatial := H.spatial
  limit := H.limit
  path := H.path

/-- The annular sizes of the initial fields are those of the dilated pair. -/
theorem initial_size (e : ℕ → ℝ) (hv : B.product.Vacuum) (j q : ℕ) :
    (B.product.cartesian e).initialSize c.α j q =
      holderNorm shellA q c.α (fun z => Z.dilatedMetric (Extension.Classical.radius j • z) - eSym) +
        holderNorm shellA q c.α (fun z => Extension.Classical.radius j •
          Z.dilatedSecond τ (Extension.Classical.radius j • z)) := by
  have h0 : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,B.length.le⟩
  have e₁ : (fun z => (B.product.cartesian e).spatial 0 (radius j • z) - 1) =
      fun z => symEntries (Z.dilatedMetric (Extension.Classical.radius j • z) - eSym) :=
    funext fun z => by
      rw [B.product.cartesian_spatial e h0,map_sub]
      exact congrArg₂ _ ((congrArg coefMatrix (H.metric _)).trans (coef_form _))
        Extension.Classical.entries_e.symm
  have e₂ : (fun z => radius j • (B.product.cartesian e).k 0 (radius j • z)) =
      fun z => symEntries (Extension.Classical.radius j •
        Z.dilatedSecond τ (Extension.Classical.radius j • z)) := funext fun z => by
    rw [cartesian_k e hv h0,map_smul]
    exact congrArg _ ((congrArg coefMatrix (H.second _)).trans (coef_form _))
  have hd (r a : ℝ) : ContDiff ℝ ∞ fun z : X => a • r • z :=
    (contDiff_id.const_smul r).const_smul a
  have s₁ : ContDiff ℝ ∞ fun z : X =>
      Z.dilatedMetric (Extension.Classical.radius j • z) - eSym :=
    (Z.fields.g_smooth.comp (hd _ 4)).sub contDiff_const
  have s₂ : ContDiff ℝ ∞ fun z : X => Extension.Classical.radius j •
      Z.dilatedSecond τ (Extension.Classical.radius j • z) :=
    ((Z.fields.k_smooth.comp (hd _ 4)).const_smul (4*τ)).const_smul _
  rw [← holderNorm_isometry symEntries _ _ _ s₁,← holderNorm_isometry symEntries _ _ _ s₂,
    ← e₁,← e₂]
  rfl

/-- **Lemma** `st:fd180-3:prefix-record`. The threshold and the size constant are those of
`st:fd180-3:low-prefix`. The path of the lapse in the energy space and the slice estimates are the
conclusions of that lemma for `H.low`. -/
theorem prefix_record (hm : m ≤ prefixThreshold) : ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧
    Exterior.Prefix (prefixParameters S) m (B.product.cartesian e) := by
  obtain ⟨-,-,-,-,e,he₀,hsq,hstep,hann⟩ := Z.dilated_cap H.sign
  refine ⟨e,he₀,?_⟩
  let D := B.product
  have hv : D.Vacuum := B.product_vacuum H.vacuum
  have hM : D.Maximal := B.product_maximal H.maximal
  have hm₀ := H.size.le
  have hK : prefixCost ≤ (prefixParameters S).K := (le_max_left _ _).trans (le_max_right _ _)
  have hL {t : ℝ} (ht : t ∈ Icc 0 s) := H.low.leaf hm ht
  have hc {t : ℝ} (ht : t ∈ Icc 0 s) : MetricWeights.Comparable (D.h t) prefixRatio :=
    H.low.comparable ht
  have hs {a : ℝ} (ha : a = prefixCost * m) : ENNReal.ofReal a ≤
      ENNReal.ofReal ((prefixParameters S).K * m) := by
    rw [ha]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK hm₀)
  have hn {t : ℝ} (ht : t ∈ Icc 0 s) : ContDiff ℝ ∞ fun x => B.n (t,x) :=
    contDiffOn_univ.mp (B.lapse_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x _ => ⟨ht,mem_univ x⟩)
  have hr {t : ℝ} (ht : t ∈ Icc 0 s) : ContDiff ℝ ∞ fun x => B.rate t x :=
    contMDiff_iff_contDiff.mp (ReferenceLapse.NormalEquation.smooth_rate (D := D) ht)
  obtain ⟨w,-,hw,hw'⟩ := H.low.energy_path
  have h₁ {t : ℝ} (ht : t ∈ Icc 0 s) := cartesian_mem e hv ht one_le_prefixRatio (hc ht)
    (contDiff_const.sub ((hn ht).of_le (by simp))) (w t) (hw t ht)
  have h₂ {t : ℝ} (ht : t ∈ Icc 0 s) := cartesian_mem e hv ht one_le_prefixRatio (hc ht)
    (((hr ht).of_le (by simp)).neg) (derivWithin w (Icc 0 s) t) (hw' t ht)
  have hl (t : ℝ) : (D.cartesian e).lapse t = fun x => B.n (t,x) :=
    funext fun x => D.cartesian_lapse e t x
  have hd {t : ℝ} (ht : t ∈ Icc 0 s) : (D.cartesian e).dt t = fun x => B.rate t x :=
    funext fun x => D.cartesian_dt e ht x
  have hT {t : ℝ} (ht : t ∈ Icc 0 s) :
      (D.cartesian e).normalLapse t = fun x => B.dT B.n (t,x) := funext fun x => by
    rw [D.cartesian_normalLapse e ht,B.dT_lapse ht x,div_eq_inv_mul]
    rfl
  have hE {t : ℝ} (ht : t ∈ Icc 0 s) : (D.cartesian e).energy t +
      eLpNorm (gradientLength ((D.cartesian e).spatial t) ((D.cartesian e).normalLapse t)) 2
        ((D.cartesian e).μ t) ≤ ENNReal.ofReal ((prefixParameters S).K * m) := by
    rw [cartesian_energy e hv ht,D.cartesian_measure e ht,D.cartesian_gradient e ht,hT ht]
    refine le_trans (add_le_add_left ?_ _) ((hL ht).2.1.trans (hs rfl))
    exact le_add_self
  have h₀ : prefixThreshold ≤ 1 := prefixThreshold_mem.2.trans (by norm_num)
  refine ⟨⟨⟨hm₀,hm.trans h₀⟩,H.time,D.cartesian_geometry e hv,
    fun t ht x => (cartesian_trace e hv ht x).trans (hM (t,x) ht),fun z hz v => ?_,
    fun z hz => (hL hz.1).1 _,fun t ht => ?_,fun t ht => ?_,fun t ht => le_self_add.trans (hE ht),
    fun t ht => ?_,fun t ht => ?_,he₀,fun N => (hsq N).trans ?_,fun j => ?_,fun j hj q => ?_⟩,
    by norm_num [prefixParameters,radius],fun t ht => ?_,fun t ht => ?_,fun t ht => hE ht⟩
  · rw [D.cartesian_g e hz.1,quadratic_coef]
    exact hc hz.1 _ v
  · rw [hl]
    exact (h₁ ht).1
  · rw [hl,← gradientLength_const_sub _ 1]
    exact (h₁ ht).2
  · rw [hl]
    refine (eLpNormEssSup_le_of_ae_bound (.of_forall fun x => (Real.norm_eq_abs _).trans_le
      ((hL ht).2.2.1 x))).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hK (sq_nonneg m)
  · rw [D.cartesian_logLength e ht,D.cartesian_measure e ht]
    exact (hL ht).2.2.2.trans (hs rfl)
  · have h₃ : 2 * Z.weightedSum.toReal ≤ m := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top H.cap
      rwa [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal hm₀] at h
    have h₄ : 0 ≤ √(extensionConstant S.C_low) := Real.sqrt_nonneg _
    have h₅ : 3 * √(extensionConstant S.C_low) ≤ (prefixParameters S).K :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc _ = √(extensionConstant S.C_low) * (2 * Z.weightedSum.toReal) := by ring
      _ ≤ √(extensionConstant S.C_low) * m := mul_le_mul_of_nonneg_left h₃ h₄
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hm₀
  · have h := hstep j
    rwa [one_div] at h
  · have hj' : 3 ≤ j := (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).mp hj
    refine (H.initial_size e hv j q).trans_le ((hann j hj' q).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
    change _ = 1/2 * S.Cann q * (radius j ^ (-(1/2:ℝ)) * e j)
    rw [← mul_assoc,neg_div]
    rfl
  · rw [hd ht]
    exact (h₂ ht).1.neg.congr_norm ((hr ht).continuous.aestronglyMeasurable)
      (.of_forall fun x => congrArg norm (neg_neg (B.rate t x)))
  · rw [hd ht,← gradientLength_const_sub _ 0]
    simpa using (h₂ ht).2

end Framed.SignedPrefix
end Curvature.Optical.Lapse
