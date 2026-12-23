import Curvature.Strategy.Framed.ReferenceExterior
import Curvature.Strategy.Selected.AnnulusBounds
import Curvature.Strategy.Selected.Normal

/-!
# Reference supplier for the exterior datum

Lemma `st:fd152-4:reference-exterior`. The normal graph of a selected datum satisfies the
hypotheses of the reference exterior lemma, with the size `m`, the signed cap and the smaller of the
distortion thresholds. Its lapse path and its normal prefix are retained. The annulus estimates with
the fixed witnesses give the exterior datum, with the sequences `18C R^{-3/2}E_j`, `18C R^{-1/2}E_j`
for `R = 2^j ≥ R_p` and the comparison `2e^{2d_*}` of the normal graph.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Selected

open scoped Sobolev.Homogeneous
open Angular (Space Sphere)
open Exterior (radius radius_pos enlargedEnvelope)
open NormalGraph (prefixConstant one_le_prefixConstant referenceSize_eq)
open Optical.Lapse (NormalData ReferenceBounds ReferenceConstants prefixParameters)
open Provisional (Choices ExteriorData HomogeneousPath)
open Sobolev (ScalarEnergy)
open Sobolev.Homogeneous (DotH1)

universe u

/-- A path in the sum of the `L⁶` norm and the gradient norm is a path in the gradient norm. -/
theorem homogeneous_path {S : ℝ} (B : Optical.Lapse.Framed S) {w : ℝ → ScalarEnergy}
    (hw : ContDiffOn ℝ 1 w (Icc 0 S))
    (hv : ∀ t ∈ Icc 0 S, ScalarEnergy.value (w t) =ᵐ[volume] fun x => 1 - B.n (t,x)) :
    HomogeneousPath B := by
  let L : ScalarEnergy →L[ℝ] DotH1 ℝ ℝ :=
    ProductSlab.energy.symm.toLinearMap.mkContinuous 1 fun u => by
      change ‖ProductSlab.energy.symm u‖ ≤ 1 * ‖u‖
      rw [one_mul,← DotH1.norm_gradient,← ProductSlab.energy_gradient,
        LinearEquiv.apply_symm_apply,ScalarEnergy.norm_eq]
      exact le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨fun t => L (w t),L.contDiff.comp_contDiffOn hw,fun t ht => ?_⟩
  refine Filter.EventuallyEq.trans (.of_eq ?_) (hv t ht)
  change ((ProductSlab.energy.symm (w t)).value : _ → ℝ) = _
  rw [← ProductSlab.energy_value,LinearEquiv.apply_symm_apply]

section Sequences
variable {E : ℕ → ℝ} {C K : ℝ}

private theorem square_summable (hK : ∀ N, ∑ j ∈ Finset.range N, E j ^ 2 ≤ K) :
    Summable fun j => E j ^ 2 :=
  summable_of_sum_range_le (fun _ => sq_nonneg _) hK

private theorem weighted_summable (hK : ∀ N, ∑ j ∈ Finset.range N, E j ^ 2 ≤ K) :
    Summable fun j : ℕ => (2:ℝ)^(3*j) * (C * radius j ^ (-(3/2:ℝ)) * E j) ^ 2 := by
  refine ((square_summable hK).mul_left (C^2)).congr fun j => ?_
  have h : (2:ℝ)^(3*j) * (radius j ^ (-(3/2:ℝ))) ^ 2 = 1 := by
    rw [← Real.rpow_natCast (radius j ^ (-(3/2:ℝ))) 2,← Real.rpow_mul (radius_pos j).le,
      pow_mul',show ((2:ℝ)^j)^3 = radius j ^ (3:ℝ) from (Real.rpow_natCast _ 3).symm,
      ← Real.rpow_add (radius_pos j)]
    norm_num
  calc C^2 * E j ^ 2 = ((2:ℝ)^(3*j) * (radius j ^ (-(3/2:ℝ))) ^ 2) * (C^2 * E j ^ 2) := by
        rw [h,one_mul]
    _ = _ := by ring

private theorem deviation_tendsto (hC : 0 ≤ C) (hE : ∀ j, 0 ≤ E j)
    (hK : ∀ N, ∑ j ∈ Finset.range N, E j ^ 2 ≤ K) :
    Tendsto (fun j : ℕ => C * radius j ^ (-(1/2:ℝ)) * E j) atTop (𝓝 0) := by
  have h₀ : Tendsto E atTop (𝓝 0) := by
    have h := (square_summable hK).tendsto_atTop_zero.sqrt
    rw [Real.sqrt_zero] at h
    exact h.congr fun j => Real.sqrt_sq (hE j)
  refine squeeze_zero (fun j => mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (radius_pos j).le _))
    (hE j)) (fun j => ?_) (by simpa using h₀.const_mul C)
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC ?_) (hE j)
  exact Real.rpow_le_one_of_one_le_of_nonpos (Exterior.PhaseScales.one_le_radius j) (by norm_num)

end Sequences

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A} {P : Choices p} {q : Numbers}

namespace Datum
variable (Y : Datum.{u} P q)

/-- The normal graph of a selected datum with the bounds (B1), (B3) and (B4) at the size `m`. -/
def normalData : NormalData Y.S q.m :=
  Slab.normalData (𝒯 := Y.R.phases.fixed) Y.R.label Y.R.small (zero_lt_one.trans_le q.one_le_M)
    (Y.bootstrap Y.S Y.R.S.positive le_rfl (some .b1) (by decide))
    (Y.bootstrap Y.S Y.R.S.positive le_rfl (some .b3) (by decide))
    (Y.bootstrap Y.S Y.R.S.positive le_rfl (some .b4) (by decide))

@[simp] theorem normalData_framed : Y.normalData.toFramed = Y.framed := rfl

/-- The hypotheses of the reference exterior lemma, for the joined pair, the sign `s` and the size
`2d_CE ≤ ε`. -/
theorem reference_slab :
    Optical.Lapse.ReferenceSlab (joined Y.D) Y.s.val q.ε Y.normalData where
  sign := Y.s.property.symm
  scale := q.scale
  ratio := q.ε_le_m
  cap := (congrArg (2 * ·) (referenceSize_eq (joined Y.D)).symm).trans_le Y.reference_small
  metric x := (Y.cap_dilation x).1
  second x := by
    ext v w
    exact (Y.cap_dilation x).2 v w
  limit := Y.lapse_limit
  path := Y.gradient_path

/-- The cap values of the original signed phases on the normal graph. -/
theorem cap_values :
    Provisional.CapValues P.toPreparation Y.input Y.threshold Y.geometry.transported where
  metric := Y.initial.metric
  second x u v := (Y.framed.product_k (0,x) u v).trans (Y.initial.second x u v)
  incoming := Y.initial.incoming
  outgoing := Y.initial.outgoing

/-- The affine caps of the two increasing phases outside the ball of radius `3/2`. -/
theorem rising_cap (σ : Sign) (x : Space) (hx : 3/2 < ‖x‖) (w : Sphere) :
    rising Y.geometry.transported σ (0,x,w) = ⟪x,w.val⟫ := by
  rw [rising,Y.cap_values.v,double_argument,neg_neg]
  exact (P.toPreparation.U_graph Y.input Y.threshold).2.2.1 x hx.le w

variable {k : ReferenceConstants A}

/-- The exterior datum of the normal graph with `Λ = 2e^{2d_*}`, `2^J = R_p`,
`a_j = 18C R^{-3/2}E_j` and `δ_j = 18C R^{-1/2}E_j`. -/
def exteriorData (H : ReferenceBounds k Y.normalData) (hm : q.m ≤ k.m₀) :
    ExteriorData P.toPreparation Y.input Y.threshold (prefixConstant q.d)
      Y.geometry.transported :=
  let e := H.exterior.choose
  let E := enlargedEnvelope q.m e
  have he : (∀ j, 0 ≤ e j) ∧
      Exterior.Prefix (prefixParameters A) q.m (Y.framed.product.cartesian e) ∧
        ∀ N, ∑ j ∈ Finset.range N, E j ^ 2 ≤ (k.K * q.m) ^ 2 :=
    ⟨H.exterior.choose_spec.1,H.exterior.choose_spec.2.1,H.exterior.choose_spec.2.2.1⟩
  have hE (j : ℕ) : 0 ≤ E j := Exterior.enlargedEnvelope_nonneg he.1 j
  have hC : 0 ≤ 18 * annulusCost k.B k.Cq :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) ((k.Cq_pos 4).le.trans (le_max_right _ _)))
  have hl : ∀ t ∈ Icc 0 Y.S, ∀ x : Space, Y.framed.n (t,x) ∈ Icc (1/2:ℝ) 1 :=
    fun t ht x => H.lapse (t,x) ⟨ht,mem_univ _⟩
  have hc : ∀ t ∈ Icc 0 Y.S, ∀ x v : Space, (prefixConstant q.d)⁻¹ * ‖v‖^2 ≤ Y.framed.g (t,x) v v ∧
      Y.framed.g (t,x) v v ≤ prefixConstant q.d * ‖v‖^2 :=
    fun t ht x v => Y.compared (t,x) ⟨ht,mem_univ _⟩ v
  have hb {j : ℕ} (hj : k.jp ≤ j) {t : ℝ} (ht : t ∈ Icc 0 Y.S) {x : Space}
      (hx : x ∈ Provisional.annulus j) (σ : Sign) (θ : Sphere) :=
    annulus_bounds (T := Y.geometry.transported) he.2.1 k.witness
      (hm.trans (k.thresholds.2.1.trans k.thresholds.2.2.1)) k.phase_witness (k.Cq_pos 4).le
      (hm.trans k.thresholds.2.1)
      ((le_mul_of_one_le_left (radius_pos k.jb).le one_le_two).trans k.outer)
      (fun σ => rising_input Y.geometry.transported σ (one_le_prefixConstant q.nonneg) hl hc e
        (by norm_num) (Y.rising_cap σ)) hj ht hx σ θ
  { one_le := one_le_prefixConstant q.nonneg
    limit := Y.lapse_limit
    lapse := hl
    comparison := hc
    initial := Y.cap_values
    J := k.jp
    a := fun j => 18 * annulusCost k.B k.Cq * radius j ^ (-(3/2:ℝ)) * E j
    δ := fun j => 18 * annulusCost k.B k.Cq * radius j ^ (-(1/2:ℝ)) * E j
    a_nonneg := fun j _ =>
      mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (radius_pos j).le _)) (hE j)
    δ_nonneg := fun j _ =>
      mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (radius_pos j).le _)) (hE j)
    summable := weighted_summable he.2.2
    tendsto := deviation_tendsto hC hE he.2.2
    zeroth := fun _ hj _ ht _ hx σ θ => (hb hj ht hx σ θ).1
    higher := fun _ hj _ ht _ hx σ θ => (hb hj ht hx σ θ).2 }

end Datum

/-- **Lemma** `st:fd152-4:reference-exterior`. For any witnesses of the reference exterior lemma at
the selected extension there are `d_ext, m_ext ∈ (0,1]`, chosen before the preparation and the
datum, so that every selected datum with `d_* ≤ d_ext` and `m ≤ m_ext` has the exterior datum with
`Λ = 2e^{2d_*}`, the path `1 - n ∈ C¹([0,S])` in the sum of the `L⁶` and gradient norms and in the
gradient norm, both outputs of the reference lemma at these witnesses, and all items of the normal
graph lemma (its statement `normal_graph` has the condition `m ≤ 1`, which holds here). -/
theorem reference_exterior (k : ReferenceConstants A)
    (hk : ∀ {Z : Extension.Classical.ReferenceData A} {τ ε s m : ℝ} {D : NormalData s m},
      Optical.Lapse.ReferenceSlab Z τ ε D → ∀ d ∈ Icc 0 k.d₀,
        D.distortion ≤ ENNReal.ofReal d → m ≤ k.m₀ → ReferenceBounds k D) :
    ∃ d_ext ∈ Ioc (0:ℝ) 1, ∃ m_ext ∈ Ioc (0:ℝ) 1,
      ∀ {p : Initial.Annulus.Parameters A} {P : Choices p} {q : Numbers} (Y : Datum.{u} P q),
        q.d ≤ d_ext → q.m ≤ m_ext →
          Nonempty (ExteriorData P.toPreparation Y.input Y.threshold (prefixConstant q.d)
            Y.geometry.transported) ∧
          (∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ 1 w (Icc 0 Y.S) ∧
            ∀ t ∈ Icc 0 Y.S, ScalarEnergy.value (w t) =ᵐ[volume] fun x => 1 - Y.framed.n (t,x)) ∧
          HomogeneousPath Y.framed ∧ ReferenceBounds k Y.normalData ∧
          (type_of% Y.normal_graph) ∧ (type_of% Y.derivatives) ∧ (type_of% Y.gradient_three) ∧
          (type_of% Y.curvature_path) ∧ (type_of% Y.lapse_gradient) := by
  refine ⟨k.d₀,k.distortion,min 1 k.m₀,⟨lt_min one_pos k.thresholds.1,min_le_left _ _⟩,
    fun Y hd hm => ?_⟩
  have hm₀ := hm.trans (min_le_right _ _)
  have H : ReferenceBounds k Y.normalData := hk Y.reference_slab _ ⟨Numbers.nonneg _,hd⟩ Y.shear hm₀
  obtain ⟨w,hw,hv,-⟩ := H.path
  exact ⟨⟨Y.exteriorData H hm₀⟩,⟨w,hw,hv⟩,homogeneous_path Y.framed hw hv,H,Y.normal_graph,
    Y.derivatives,Y.gradient_three,Y.curvature_path,Y.lapse_gradient⟩

end Curvature.Strategy.Selected
