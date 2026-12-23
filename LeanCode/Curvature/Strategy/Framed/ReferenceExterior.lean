import Curvature.Exterior.Phase
import Curvature.Strategy.Framed.Estimates.Critical
import Curvature.Strategy.Framed.PrefixRecord

/-!
# Low lapse and exterior inputs of a reference slab

Lemma `st:a20-reference-unit:exterior`. The exterior radii, thresholds and constants are fixed by
the extension choices, before the joined pair, the sign and the slab. A framed normal product with a
small signed dilated cap has the low and critical lapse bounds. In the same labels it is a normal
prefix, and the first derivatives of its metric decay with the enlarged envelope.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Exterior

open Sobolev (axis)
open Weighted (JetIndex mem_indices)
open Mixed (unitIndex)

/-- The scaled norm of order one contains the sum of the first derivatives. -/
theorem first_le_scaledNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}
    {U : Set Einstein.SpatialVector} (u : Einstein.SpatialVector → E) {x : Einstein.SpatialVector}
    (hx : x ∈ U) :
    ∑ a : Fin 3, ENNReal.ofReal R * ‖fderiv ℝ u x (axis a)‖ₑ ≤ scaledNorm R U 1 u := by
  let φ (a : Fin 3) : JetIndex 1 := ⟨unitIndex a,mem_indices.mpr (Weighted.degree_unit a).le⟩
  have hφ : Function.Injective φ := fun a b h => by
    have h₁ : (unitIndex a : Weighted.Index) = unitIndex b := congrArg Subtype.val h
    by_contra hab
    have h₂ := congrFun h₁ a
    rw [unitIndex,unitIndex,Pi.single_eq_same,Pi.single_eq_of_ne hab] at h₂
    exact one_ne_zero h₂
  let F (γ : JetIndex 1) : ℝ≥0∞ := ENNReal.ofReal (R ^ Weighted.degree γ.val) *
    ⨆ x ∈ U, ‖Extension.Classical.classicalPartial γ.val u x‖ₑ
  have h : ∑ a : Fin 3, F (φ a) ≤ ∑ γ, F γ := by
    rw [← Finset.sum_image fun a _ b _ h => hφ h]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) h
  change _ ≤ ENNReal.ofReal (R ^ Weighted.degree (unitIndex a)) * _
  rw [Weighted.degree_unit,pow_one]
  refine mul_le_mul_right ?_ _
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le x hx le_rfl)
  change _ = ‖Sobolev.directional (Sobolev.coordinateDirections (unitIndex a)) u x‖ₑ
  rw [Weighted.coordinateDirections_unit]
  rfl

end Curvature.Exterior

namespace Curvature.Optical.Lapse

open Buffer (coefMatrix coefMatrix_apply)
open DivCurl (arrayNorm arrayNorm_sq)
open Exterior (Coefficients.Witness Phase.Conclusion enlargedEnvelope radius radius_pos)
open Extension.Classical (Choices Setup ReferenceData matrixField symEntries)
open Extension.Classical.Final (extensionConstant extensionConstant_ge)
open Green.LogLapse (R)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open ReferenceLapse (tensorH1)
open Sobolev (ScalarEnergy axis)
open scoped Sobolev.Homogeneous

namespace Framed

variable {s : ℝ} (B : Framed s)

/-- The length of the array of the first Cartesian derivatives of the metric coefficients of the
leaf at time t. -/
def metricSlope (t : ℝ) (y : X) : ℝ := arrayNorm fun p : Fin 3 × Fin 3 × Fin 3 =>
  fderiv ℝ (fun x => B.g (t,x) (axis p.2.1) (axis p.2.2)) y (axis p.1)

variable {B} in
/-- The array of first derivatives is bounded by the sum of the three directional derivatives of
the Cartesian fields. -/
theorem metricSlope_le (hv : B.product.Vacuum) (e : ℕ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 s) (y : X) :
    B.metricSlope t y ≤ ∑ a : Fin 3, ‖fderiv ℝ ((B.product.cartesian e).spatial t) y (axis a)‖ := by
  let G := (B.product.cartesian e).spatial t
  have hs : ContDiff ℝ ∞ G := contDiffOn_univ.mp
    (AngularGeometry.NormalSlab.cartesian_patch e hv ht).smooth_metric
  have hd := hs.differentiable (by simp) y
  have hc (a i j : Fin 3) : fderiv ℝ (fun x => B.g (t,x) (axis i) (axis j)) y (axis a) =
      fderiv ℝ G y (axis a) i j := by
    have he : (fun x => B.g (t,x) (axis i) (axis j)) = fun x => G x i j := funext fun x =>
      (congrFun (congrFun (B.product.cartesian_spatial e ht x) i) j).symm
    rw [he]
    exact RicciCoordinates.part_coord hd a i j
  have hq (A : Einstein.Mat 3) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
    rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
    simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]
  have h : B.metricSlope t y = √(∑ a : Fin 3, ‖fderiv ℝ G y (axis a)‖ ^ 2) := by
    rw [metricSlope,arrayNorm]
    simp only [Fintype.sum_prod_type,hc,hq]
  rw [h]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

end Framed

/-- The constants of `st:a20-reference-unit:exterior` for the extension choices: the bound of the
distortion, the thresholds, the constants C and K, the radii `R_* = 2^jb` and `R_p = 2^jp` and the
bounds of the exterior coefficients. The coefficient bounds are functions of the annulus constants
and use at order q the entries up to `q+10`. The radius `R_*` uses the entries up to three, the
radius `R_p` those up to twelve. The phase bounds are the ones of `st:a16-exterior:phase` for the
coefficient bounds. -/
structure ReferenceConstants {c : Choices} (S : Setup c) where
  d₀ : ℝ
  m₀ : ℝ
  C : ℝ
  K : ℝ
  jb : ℕ
  jp : ℕ
  ηb : ℝ
  ηp : ℝ
  coef : (ℕ → ℝ) → ℕ → ℝ
  distortion : d₀ ∈ Ioc (0:ℝ) 1
  one_le_C : 1 ≤ C
  one_le_K : 1 ≤ K
  inner : 16 ≤ 2 * radius jb
  outer : 2 * radius jb ≤ radius jp
  thresholds : 0 < m₀ ∧ m₀ ≤ ηp ∧ ηp ≤ ηb ∧ ηb ≤ 1
  coef_congr : ∀ A A' q, (∀ i ≤ q+10, A i = A' i) → coef A q = coef A' q
  coefficients : ∀ p : Exterior.Parameters, p.Λ = prefixRatio → p.K = (prefixParameters S).K →
    (∀ i ≤ 3, p.A i = (prefixParameters S).A i) → Coefficients.Witness p jb ηb (coef p.A)
  phase : ∀ p : Exterior.Parameters, p.Λ = prefixRatio → p.K = (prefixParameters S).K →
    (∀ i ≤ 12, p.A i = (prefixParameters S).A i) →
      Phase.Conclusion p (3/2) jp ηp (Exterior.Phase.cost one_le_prefixRatio (coef p.A))

namespace ReferenceConstants

variable {c : Choices} {S : Setup c} (k : ReferenceConstants S)

/-- The bounds `B_q` of the exterior coefficients. -/
def B : ℕ → ℝ := k.coef (prefixParameters S).A

/-- The bounds `C_q` of the exterior phases. -/
def Cq : ℕ → ℝ := Exterior.Phase.cost one_le_prefixRatio k.B

theorem witness : Coefficients.Witness (prefixParameters S) k.jb k.ηb k.B :=
  k.coefficients _ rfl rfl fun _ _ => rfl

theorem phase_witness : Phase.Conclusion (prefixParameters S) (3/2) k.jp k.ηp k.Cq :=
  k.phase _ rfl rfl fun _ _ => rfl

theorem Cq_pos (q : ℕ) : 0 < k.Cq q := Exterior.Phase.cost_pos _ _ _

end ReferenceConstants

/-- The data of `st:a20-reference-unit:exterior`: a framed normal product of size `m ≥ ε` whose
cap is the signed dilation of a joined pair of weighted size at most `ε/2`, with normalized lapse
and a continuously differentiable path of lapse gradients. -/
structure ReferenceSlab {c : Choices} {S : Setup c} (Z : ReferenceData S) (τ ε : ℝ) {s m : ℝ}
    (D : NormalData s m) : Prop where
  sign : τ = 1 ∨ τ = -1
  scale : ε ∈ Ioc (0:ℝ) 1
  ratio : ε ≤ m
  cap : 2 * Z.weightedSum ≤ ENNReal.ofReal ε
  metric : ∀ x, D.g (0,x) = RicciCoordinates.form (matrixField Z.dilatedMetric x)
  second : ∀ x, D.product.k (0,x) = RicciCoordinates.form (matrixField (Z.dilatedSecond τ) x)
  limit : ∀ t ∈ Icc 0 s, Tendsto (fun x => D.n (t,x)) (cocompact X) (𝓝 1)
  path : D.GradientPath

/-- The conclusions of `st:a20-reference-unit:exterior`. The critical sums are those of
`st:a20-reference-lapse:critical`, in mixed norms over the slab and on every closed leaf. The
square sums of the enlarged envelope are bounded over all finite initial segments. -/
structure ReferenceBounds {c : Choices} {S : Setup c} (k : ReferenceConstants S) {s m : ℝ}
    (D : NormalData s m) : Prop where
  path : ∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ 1 w (Icc 0 s) ∧
    (∀ t ∈ Icc 0 s, ScalarEnergy.value (w t) =ᵐ[volume] fun x => 1 - D.n (t,x)) ∧
      ∀ t ∈ Icc 0 s, ScalarEnergy.value (derivWithin w (Icc 0 s) t) =ᵐ[volume]
        fun x => -D.rate t x
  lapse : ∀ z ∈ slab s, 1/2 ≤ D.n z ∧ D.n z ≤ 1
  deviation : ∀ z ∈ slab s, |1 - D.n z| ≤ k.C * m^2
  comparable : ∀ t ∈ Icc 0 s, Comparable (D.leafMetric t) (2 * Real.exp 2)
  leaf : ∀ {t : ℝ} (ht : t ∈ Icc 0 s),
    eLpNorm (R (D.leaf_riemannian ht)) 2 (volumeMeasure (D.leaf_riemannian ht)) +
      tensorH1 (D.leaf_riemannian ht) (D.leafK t) ≤ ENNReal.ofReal (k.C * m)
  mixed : D.criticalMixed s ≤ ENNReal.ofReal (k.C * m)
  slice : ∀ t ∈ Icc 0 s, D.criticalSlice t ≤ ENNReal.ofReal (k.C * m)
  exterior : ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧
    Exterior.Prefix (prefixParameters S) m (D.product.cartesian e) ∧
      (∀ N, ∑ j ∈ Finset.range N, enlargedEnvelope m e j ^ 2 ≤ (k.K * m) ^ 2) ∧
        ∀ t ∈ Icc 0 s, ∀ j, k.jb ≤ j → ∀ y : X, radius j ≤ ‖y‖ → ‖y‖ ≤ 2 * radius j →
          D.metricSlope t y ≤ k.K * radius j ^ (-(3/2:ℝ)) * enlargedEnvelope m e j

namespace ReferenceSlab

variable {c : Choices} {S : Setup c} {Z : ReferenceData S} {τ ε s m : ℝ} {D : NormalData s m}
    (H : ReferenceSlab Z τ ε D)
include H

theorem signed (hD : D.distortion ≤ 1) : D.SignedPrefix Z τ m where
  sign := H.sign
  time := D.time
  size := D.size
  vacuum := D.vacuum
  maximal := D.maximal
  metric := H.metric
  second := H.second
  cap := H.cap.trans (ENNReal.ofReal_le_ofReal H.ratio)
  distortion := hD
  curvature := D.curvature
  spatial := D.spatial
  limit := H.limit
  path := H.path

/-- The initial metric error in the operator norm. -/
theorem initial_error : D.initialError ≤ ENNReal.ofReal (extensionConstant S.C_low * ε) := by
  have hC : 0 ≤ extensionConstant S.C_low := zero_le_two.trans (extensionConstant_ge S.C_low_ge)
  have h₃ : 2 * Z.weightedSum.toReal ≤ ε := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top H.cap
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal H.scale.1.le] at h
  refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
  have he : MetricWeights.matrix (D.leafMetric 0) x - 1 =
      symEntries (Z.dilatedMetric x - Extension.Classical.eSym) := by
    rw [map_sub]
    refine congrArg₂ _ (Matrix.ext fun i j => ?_) Extension.Classical.entries_e.symm
    rw [MetricWeights.matrix,Chart.gram_apply]
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    change D.g (0,x) (axis i) (axis j) = _
    rw [H.metric]
    exact RicciCoordinates.form_axis _ i j
  rw [he]
  have h := (Z.dilated_cap H.sign).2.2.2.1 x
  refine (opNorm_le_frobenius _).trans ?_
  rw [symEntries.norm_map]
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_left h₃ hC
  linarith

end ReferenceSlab

/-- The first derivatives of the metric of a normal prefix on a dyadic annulus. -/
theorem prefix_slope {p : Exterior.Parameters} {jb : ℕ} {ηb : ℝ} {b : ℕ → ℝ}
    (W : Coefficients.Witness p jb ηb b) {s m : ℝ} {B : Framed s} (hv : B.product.Vacuum)
    {e : ℕ → ℝ} (h : Exterior.Prefix p m (B.product.cartesian e)) (hm : m ≤ ηb) {t : ℝ}
    (ht : t ∈ Icc 0 s) {j : ℕ} (hj : jb ≤ j) {y : X} (hy : radius j ≤ ‖y‖)
    (hy' : ‖y‖ ≤ 2 * radius j) :
    B.metricSlope t y ≤ b 1 * radius j ^ (-(3/2:ℝ)) * enlargedEnvelope m e j := by
  have hr : 0 < radius j := radius_pos j
  have hb := (W.annular h hm (pow_le_pow_right₀ one_le_two hj) 1).1.forms t ht
  let G := (B.product.cartesian e).spatial t
  have h₁ := (Exterior.first_le_scaledNorm (R := radius j) (G - 1)
    (show y ∈ Exterior.annulus (radius j) from ⟨hy,hy'⟩)).trans (le_self_add.trans hb)
  have hd (a : Fin 3) : fderiv ℝ (G - 1) y (axis a) = fderiv ℝ G y (axis a) :=
    congrArg (fun L : X →L[ℝ] Einstein.Mat 3 => L (axis a)) (fderiv_sub_const (1 : Einstein.Mat 3))
  have he : 0 ≤ enlargedEnvelope m e j :=
    Exterior.enlargedEnvelope_nonneg h.input.nonneg j
  have hE : (B.product.cartesian e).enlarged m j =
      radius j ^ (-(1/2:ℝ)) * enlargedEnvelope m e j := by
    have h₀ : radius j ^ (-(1/2:ℝ)) * radius j ^ (-(1/2:ℝ)) = (radius j)⁻¹ := by
      rw [← Real.rpow_add hr,← Real.rpow_neg_one]
      norm_num
    change radius j ^ (-(1/2:ℝ)) * e j + m^2 / radius j =
      radius j ^ (-(1/2:ℝ)) * (e j + m^2 * radius j ^ (-(1/2:ℝ)))
    rw [div_eq_mul_inv (m^2),← h₀]
    ring
  have h₂ : radius j * ∑ a : Fin 3, ‖fderiv ℝ G y (axis a)‖ ≤
      b 1 * (radius j ^ (-(1/2:ℝ)) * enlargedEnvelope m e j) := by
    rw [hE] at h₁
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (W.positive 1).le
      (mul_nonneg (Real.rpow_nonneg hr.le _) he))).mp (le_trans (le_of_eq ?_) h₁)
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Eq.trans ?_ (congrArg (fun A : Einstein.Mat 3 => ENNReal.ofReal (radius j) * ‖A‖ₑ)
      (hd a).symm)
    rw [ENNReal.ofReal_mul hr.le,ofReal_norm]
  have h₃ : radius j ^ (-(1/2:ℝ)) = radius j * radius j ^ (-(3/2:ℝ)) := by
    rw [← Real.rpow_one_add' hr.le (by norm_num)]
    norm_num
  refine (Framed.metricSlope_le hv e ht y).trans (le_of_mul_le_mul_left (h₂.trans_eq ?_) hr)
  rw [h₃]
  ring

/-- The phase conclusion with the threshold of a second coefficient list having the same bound of
order two. -/
private theorem phase_transfer {Λ K ηb R₀ : ℝ} (hΛ : 1 ≤ Λ) {p : Exterior.Parameters}
    {b b' : ℕ → ℝ} {jb j₀ : ℕ} (hl : p.Λ = Λ) (hk : p.K = K)
    (hc : Exterior.Phase.cap b 2 = Exterior.Phase.cap b' 2) (h : Coefficients.Witness p jb ηb b)
    (hj : max (2*radius jb) (max (2*R₀) (16*√Λ)) < radius j₀) :
    Phase.Conclusion p R₀ j₀ (Exterior.Phase.smallness hΛ K ηb (Exterior.Phase.cap b' 2))
      (Exterior.Phase.cost hΛ b) := by
  subst hl hk
  rw [← hc]
  exact Exterior.Phase.apply_witness h hj

/-- **Lemma** `st:a20-reference-unit:exterior`. All constants are chosen from the extension choices
before the joined pair, the sign, the sizes and the slab. -/
theorem reference_exterior {c : Choices} (S : Setup c) : ∃ k : ReferenceConstants S,
    ∀ {Z : ReferenceData S} {τ ε s m : ℝ} {D : NormalData s m}, ReferenceSlab Z τ ε D →
      ∀ d ∈ Icc 0 k.d₀, D.distortion ≤ ENNReal.ofReal d → m ≤ k.m₀ → ReferenceBounds k D := by
  let q := prefixParameters S
  obtain ⟨jb,ηb,coef,hcoef,hco⟩ := Exterior.Coefficients.coefficients one_le_prefixRatio q.size q.A
    (q.nonneg 3)
  have W : Coefficients.Witness q jb ηb (coef q.A) := hco q rfl rfl fun _ _ => rfl
  obtain ⟨jp,hjp⟩ := Exterior.PhaseScales.choose (radius jb) (3/2) prefixRatio
  let ηp := Exterior.Phase.smallness one_le_prefixRatio q.K ηb (Exterior.Phase.cap (coef q.A) 2)
  have hηp : ηp ∈ Ioc (0:ℝ) ηb := Exterior.Phase.smallness_mem _ q.size W.small.1 _
  let K := max (max 1 (coef q.A 1)) (max (q.K + √2) (extensionConstant S.C_low))
  have hK : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨d₁,m₁,C₁,_,_,_,_,hd₁,hm₁,hC₁,-,-,crit⟩ := critical_lapse hK jb
  refine ⟨{
    d₀ := min 1 d₁
    m₀ := min prefixThreshold (min ηp m₁)
    C := max prefixCost C₁
    K := K
    jb := jb
    jp := jp
    ηb := ηb
    ηp := ηp
    coef := coef
    distortion := ⟨lt_min one_pos hd₁,min_le_left _ _⟩
    one_le_C := one_le_prefixCost.trans (le_max_left _ _)
    one_le_K := hK
    inner := by linarith [W.large]
    outer := (le_max_left _ _).trans hjp.le
    thresholds := ⟨lt_min prefixThreshold_mem.1 (lt_min hηp.1 hm₁),
      (min_le_right _ _).trans (min_le_left _ _),hηp.2,W.small.2⟩
    coef_congr := hcoef
    coefficients := hco
    phase := fun p hl hk hp => ?_ },?_⟩
  · have hw := hco p hl hk fun i hi => hp i (by omega)
    have hc : Exterior.Phase.cap (coef p.A) 2 = Exterior.Phase.cap (coef q.A) 2 :=
      Exterior.Phase.cap_congr (hcoef p.A q.A 2 hp)
    exact @phase_transfer _ _ _ _ one_le_prefixRatio _ _ _ _ _ hl hk hc hw hjp
  · intro Z τ ε s m D H d hd hD hm
    have hm₀ : m ≤ prefixThreshold := hm.trans (min_le_left _ _)
    have hmp : m ≤ ηp := hm.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm₁' : m ≤ m₁ := hm.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hd₁' : d ∈ Icc 0 d₁ := ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
    have hD₁ : D.distortion ≤ 1 := hD.trans
      ((ENNReal.ofReal_le_ofReal (hd.2.trans (min_le_left _ _))).trans_eq ENNReal.ofReal_one)
    have L := H.signed hD₁
    have low := L.low
    have hε := H.scale
    have hi : D.initialError ≤ ENNReal.ofReal (K*ε) := H.initial_error.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hε.1.le))
    obtain ⟨-,hn,hn₂,hslice,hmixed⟩ := crit D ε (m/ε) d hε ((one_le_div hε.1).mpr H.ratio)
      (div_mul_cancel₀ m hε.1.ne').symm hm₁' hd₁' H.limit low.energyPath hi hD
    have hm' := D.size.le
    have hC {x : ℝ} (hx : 0 ≤ x) : C₁*x ≤ max prefixCost C₁*x :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hx
    obtain ⟨e,he,hP⟩ := L.prefix_record hm₀
    refine ⟨low.energy_path,hn,fun z hz => (hn₂ z hz).trans (hC (sq_nonneg m)),
      fun t ht => low.comparable ht,fun {t} ht => ?_,
      (hmixed s ⟨D.length,le_rfl⟩).trans (ENNReal.ofReal_le_ofReal (hC hm')),
      fun t ht => (hslice t ht).trans (ENNReal.ofReal_le_ofReal (hC hm')),
      e,he,hP,fun N => ?_,fun t ht j hj y hy hy' => ?_⟩
    · refine le_trans ?_ ((low.leaf hm₀ ht).2.1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hm')))
      exact (le_add_self.trans (add_assoc _ _ _).ge).trans le_self_add
    · refine (Exterior.envelope_sum_le (zero_le_one.trans q.size) hm' hP.input.square N).trans
        (pow_le_pow_left₀ (add_nonneg (mul_nonneg (zero_le_one.trans q.size) hm')
          (by positivity)) ?_ 2)
      have h₁ : m ≤ 1 := hmp.trans (hηp.2.trans W.small.2)
      have h₂ : (q.K+√2)*m ≤ K*m := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hm'
      have h₃ : √2*m^2 ≤ √2*m := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hm' h₁) (Real.sqrt_nonneg 2)
      linarith
    · refine (prefix_slope W (D.product_vacuum D.vacuum) hP (hmp.trans hηp.2) ht hj hy hy').trans ?_
      have hE := Exterior.enlargedEnvelope_nonneg (η := m) he j
      have hr := Real.rpow_nonneg (radius_pos j).le (-(3/2:ℝ))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) hr) hE

end Curvature.Optical.Lapse
