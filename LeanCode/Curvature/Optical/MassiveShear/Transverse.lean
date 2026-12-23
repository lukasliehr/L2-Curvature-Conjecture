import Curvature.Optical.MassiveShear.Differentiation.Statement
import Curvature.Optical.MassiveShear.Transverse.Curvature

/-!
# The normal derivative of the split

This is `st:fd116-2:transverse`. The derivative `D_{bN}U` solves the shifted equation with the right
side `g = D_{bN}F_τ - [D_{bN},D]U`. Compact smooth sections test `g` with the bound `Cη` in the norm
of `H¹(P)`: the gradient of `Zτ` is integrated by parts, the principal and normal-map terms have
cost `Cη²`, and the curvature is paired in `H^{-1/2} × H^{1/2}`. The adjoint of the inverse then
gives the bound of `D_{bN}U` in `L²`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry.PositivePhase
open Angular (Sphere Space)
open Heat.Parameter (Time)
open Massive (W₂ block₂ clifford₂)
open Massive.Graph (graphCost graphCost_one)
open Sharp (X)
open Transverse (Tests covec covec_inner orderCost orderCost_pos area_integral source_parts
  blockCost_nonneg)

attribute [local instance] InnerProductSpace.complexToReal

/-- The square integral norm of a sum of three terms in one pairing. -/
theorem Transverse.split_integral {F A B E : X → ℂ} (h : ∀ y, F y = A y + B y - E y)
    (hF : Integrable F) (hB : Integrable B) (hE : Integrable E) {a b e : ℝ}
    (h₁ : ‖∫ y, A y‖ ≤ a) (h₂ : ‖∫ y, B y‖ ≤ b) (h₃ : ‖∫ y, E y‖ ≤ e) :
    ‖∫ y, F y‖ ≤ a + b + e := by
  have hA : Integrable A := ((hF.sub hB).add hE).congr (.of_forall fun y => by
    simp only [Pi.add_apply,Pi.sub_apply,h y]
    ring)
  have e₁ : ∫ y, F y = (∫ y, A y) + (∫ y, B y) - ∫ y, E y :=
    (integral_congr_ae (.of_forall h)).trans ((integral_sub (hA.add hB) hE).trans
      (congrArg (· - ∫ y, E y) (integral_add hA hB)))
  rw [e₁]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

/-- The gradient of a scalar in the covector part of the pairing. -/
theorem Transverse.source_pairing {C₀ h η : ℝ} (P : Massive.Small C₀ h η) {s : X → ℝ}
    (hs : ContDiff ℝ ∞ s) {φ : X → W₂} {A B c : ℝ} (e : Transverse.Sized 2 s A)
    (hk : HasCompactSupport φ) (hB : 0 ≤ B) (hφ : Transverse.Order block₂ P.toPlane φ B)
    (hc : ‖c‖ ≤ 1) :
    Continuous (fun y => (P.J y : ℂ) * ⟪covec fun a => c * fderiv ℝ s y (P.e y a),φ y⟫_ℂ) ∧
      ‖∫ y, (P.J y : ℂ) * ⟪covec fun a => c * fderiv ℝ s y (P.e y a),φ y⟫_ℂ‖ ≤ 4*(A*B) := by
  have h₂ := source_parts P hs e hk hB hφ
  rw [area_integral] at h₂
  have e (y : X) : (P.J y : ℂ) * ⟪covec fun a => c * fderiv ℝ s y (P.e y a),φ y⟫_ℂ =
      (c : ℂ) * ((P.J y : ℂ) * ∑ a, (fderiv ℝ s y (P.e y a) : ℂ) * (φ y).ofLp.2 a) := by
    rw [covec_inner,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    ring
  refine ⟨?_,?_⟩
  · rw [funext e]
    refine continuous_const.mul ((Complex.continuous_ofReal.comp
      P.J_smooth.continuous).mul (continuous_finsetSum _ fun a _ => ?_))
    refine (Complex.continuous_ofReal.comp ((hs.fderiv_right (m := ∞) (by simp)).clm_apply
      (P.regular a)).continuous).mul ?_
    exact (Transverse.part a).continuous.comp hφ.smooth.continuous
  · rw [integral_congr_ae (.of_forall e),integral_const_mul,norm_mul,Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h₂

/-- The pairing with a sum of three parts. -/
theorem Transverse.pairing_split {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {g r c φ : W} {z : Fin 2 → W} {k : Fin 2 → ℝ} (J : ℝ)
    (e : g = r + c - ∑ i, (k i : ℂ) • z i) : (J : ℂ) * ⟪g,φ⟫_ℂ =
      (J : ℂ) * ⟪r,φ⟫_ℂ + (J : ℂ) * ⟪c,φ⟫_ℂ - ∑ i, ((J * k i : ℝ) : ℂ) * ⟪z i,φ⟫_ℂ := by
  rw [e,inner_sub_left,inner_add_left,Fin.sum_univ_two,Fin.sum_univ_two,inner_add_left,
    inner_smul_left,inner_smul_left,Complex.conj_ofReal,Complex.conj_ofReal]
  push_cast
  ring

/-- The sum of the three costs of the test. -/
theorem Transverse.cost_sum {R K E s o Z c G η n : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hs : 0 ≤ s) (ho : 0 ≤ o) (hc : 0 ≤ c) (hG : 0 ≤ G) (hη : 0 ≤ η) (h₁ : η ≤ 1)
    (hn : 0 ≤ n) :
    2*R*(10*(K*η)) * (4*(E*η) + s*η + 10*(K*η)*(s*η)) * (o*n) + 4*(Z*η*(o*n)) +
        c*(s*η)*η*(G*n) ≤
      ((2*R*(10*K)*(4*E + s + 10*K*s) + 4*Z)*o + c*s*G) * η * n := by
  have e₂ : η*η ≤ η := mul_le_of_le_one_left hη h₁
  have e₃ : η*η*η ≤ η := (mul_le_mul_of_nonneg_right e₂ hη).trans e₂
  have m₁ : 0 ≤ 2*R*(10*K)*(4*E + s)*o*n + c*s*G*n := by positivity
  have m₂ : 0 ≤ 2*R*(10*K)*(10*K*s)*o*n := by positivity
  calc _ = (2*R*(10*K)*(4*E + s)*o*n + c*s*G*n)*(η*η) +
        2*R*(10*K)*(10*K*s)*o*n*(η*η*η) + 4*Z*o*n*η := by ring
    _ ≤ (2*R*(10*K)*(4*E + s)*o*n + c*s*G*n)*η + 2*R*(10*K)*(10*K*s)*o*n*η + 4*Z*o*n*η :=
      add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left e₂ m₁)
        (mul_le_mul_of_nonneg_left e₃ m₂)) _
    _ = _ := by ring

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)

theorem pair_real_smul (c : ℝ) (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    C.pair (c • U) (c • V) y = (c : ℂ) • C.pair U V y := by
  change fibreOf (WithLp.toLp 2 fun w : Sharp.Frame.Word 2 =>
      (((c • U) fun i => C.E y (w i) : ℝ) : ℂ),
    WithLp.toLp 2 fun i => (((c • V) ![C.E y i] : ℝ) : ℂ)) =
      (c : ℂ) • fibreOf (WithLp.toLp 2 fun w : Sharp.Frame.Word 2 =>
          ((U fun i => C.E y (w i) : ℝ) : ℂ),
        WithLp.toLp 2 fun i => ((V ![C.E y i] : ℝ) : ℂ))
  rw [← map_smul]
  refine congrArg fibreOf (Prod.ext (PiLp.ext fun w => ?_) (PiLp.ext fun i => ?_))
  · exact Complex.ofReal_mul _ _
  · exact Complex.ofReal_mul _ _

theorem skewPair_real_smul (c : ℝ) (U : (ℝ × Space) [×2]→L[ℝ] ℝ)
    (V : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    C.skewPair (c • U) (c • V) y = (c : ℂ) • C.skewPair U V y := by
  have h₁ := C.pair_real_smul y c U 0
  have h₂ := C.pair_real_smul y c 0 V
  rw [smul_zero] at h₁ h₂
  rw [skewPair,skewPair,h₁,h₂,smul_sub,smul_comm]

end Sheet

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
    (t : Time S)

include H in
/-- The components of the split on a cut are a smooth section in the domain of the block. -/
theorem Split.components_domain :
    D.InDomain v θ t fun y => D.components v θ U Z (t.val,y) := by
  rw [funext (H.components_eq v θ t)]
  exact D.inDomain_skew (H.squares v θ t).1.1 (H.squares v θ t).1.2
    fun y => H.at_stf t ((D.sheet v θ t).κ y) θ

/-- The constant of the section norms of the split. -/
def splitCost (T : Thresholds K) (prof : Heat.Profiles) : ℝ :=
  orderCost block₂ T.C * (2 * graphCost T.C * |expansionCost K prof|) + endpointCost T prof

theorem splitCost_nonneg (T : Thresholds K) (prof : Heat.Profiles) : 0 ≤ splitCost T prof := by
  have h₁ := (orderCost_pos block₂ T.C).le
  have h₂ : 0 ≤ graphCost T.C := zero_le_one.trans graphCost_one
  have h₃ := (endpointCost_pos T prof).le
  unfold splitCost
  positivity

include H in
/-- The section norms of the split are of size `η`. -/
theorem Split.components_order :
    Transverse.Order block₂ (D.cut v θ t) (fun y => D.components v θ U Z (t.val,y))
        (splitCost T prof * η) ∧
      ∀ y, ‖D.components v θ U Z (t.val,y)‖ ≤ splitCost T prof * η := by
  obtain ⟨M,hM⟩ := T.second (D.plane v θ t) D.small_c
  obtain ⟨u,hu,hb⟩ := D.solution_graph v θ t
  have hη := D.size.1
  have h₁ := (orderCost_pos block₂ T.C).le
  have h₂ : 0 ≤ graphCost T.C := zero_le_one.trans graphCost_one
  have h₃ := (endpointCost_pos T prof).le
  have hr := H.represents v θ t
  have hv : ⇑(block₂.include₁ (D.cut v θ t) u) =ᵐ[(D.cut v θ t).area]
      fun y => D.components v θ U Z (t.val,y) := by
    rw [hu]
    exact hr.ae
  have ho := Transverse.Order.of_graph hM.graph (H.components_domain v θ t).smooth hv
  have h₄ : orderCost block₂ T.C * ‖u‖ ≤ splitCost T prof * η := by
    have h₅ : ‖u‖ ≤ 2 * graphCost T.C * |expansionCost K prof| * η :=
      hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _)
        (by positivity)) hη)
    refine (mul_le_mul_of_nonneg_left h₅ h₁).trans ?_
    have h₆ : orderCost block₂ T.C * (2 * graphCost T.C * |expansionCost K prof| * η) =
        orderCost block₂ T.C * (2 * graphCost T.C * |expansionCost K prof|) * η := by ring
    rw [splitCost,add_mul,h₆]
    exact le_add_of_nonneg_right (mul_nonneg h₃ hη)
  have h₅ := ENNReal.ofReal_le_ofReal h₄
  refine ⟨⟨ho.smooth,ho.two.trans h₅,ho.four.trans h₅,ho.deriv.trans h₅,ho.grad.trans h₅⟩,
    fun y => (hr.bound y).trans (mul_le_mul_of_nonneg_right ?_ hη)⟩
  exact le_add_of_nonneg_left (by positivity)

/-- The constant of the tested right side. -/
def testCost (T : Thresholds K) (prof : Heat.Profiles) : ℝ :=
  (2*restCost K*(10*K) * (4*|expansionCost K prof| + splitCost T prof +
      10*K*splitCost T prof) + 4*expansionZCost K) * orderCost block₂ T.C +
    curvatureCost K * splitCost T prof * graphCost T.C

theorem curvatureCost_nonneg (D : Prepared K T prof S h η) : 0 ≤ curvatureCost K := by
  have h₅ := D.K_pos.le
  refine Finset.sum_nonneg fun i _ => ?_
  have h₇ : 0 ≤ ‖curlMap i‖ := ContinuousLinearMap.opNorm_nonneg _
  have h₈ : 0 ≤ Transverse.rank W₂ := Nat.cast_nonneg _
  have h₉ := CutTrace.multiplierCost_nonneg (show 0 ≤ 6*K^2*‖curlMap i‖ by positivity)
  positivity

theorem testCost_nonneg (D : Prepared K T prof S h η) : 0 ≤ testCost T prof := by
  have h₁ := (orderCost_pos block₂ T.C).le
  have h₂ : 0 ≤ graphCost T.C := zero_le_one.trans graphCost_one
  have h₃ := splitCost_nonneg T prof
  have h₄ := blockCost_nonneg
  have h₅ := D.K_pos.le
  have h₆ := D.curvatureCost_nonneg
  unfold testCost restCost expansionZCost
  positivity

variable (D) in
/-- The part of the source in the pairing. -/
def sourcePair (φ : X → W₂) (y : X) : ℂ := ((D.cut v θ t).J y : ℂ) * ⟪covec (fun a => (√2)⁻¹ *
  fderiv ℝ (D.radialExpansion v θ t) y ((D.cut v θ t).e y a)),φ y⟫_ℂ

variable {v θ t} {φ : X → W₂} {u : block₂.gradGraph (D.cut v θ t)}

/-- The norms of a test. -/
theorem test_order (hφ : Tests block₂ (D.cut v θ t) φ u) :
    Transverse.Order block₂ (D.cut v θ t) φ (orderCost block₂ T.C * ‖u‖) := by
  obtain ⟨M,hM⟩ := T.second (D.plane v θ t) D.small_c
  exact Transverse.Order.of_graph hM.graph hφ.smooth hφ.value

theorem test_size (T : Thresholds K) {L : Massive.Plane} (u : block₂.gradGraph L) :
    0 ≤ orderCost block₂ T.C * ‖u‖ :=
  mul_nonneg (orderCost_pos block₂ T.C).le (norm_nonneg u)

/-- The gradient of `Zτ` against a test. -/
theorem source_test (hφ : Tests block₂ (D.cut v θ t) φ u) :
    Continuous (D.sourcePair v θ t φ) ∧ ‖∫ y, D.sourcePair v θ t φ y‖ ≤
      4*(expansionZCost K * η * (orderCost block₂ T.C * ‖u‖)) := by
  have r₁ : ‖(√2)⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr one_le_two)
  exact Transverse.source_pairing (D.plane v θ t) (D.radialExpansion_smooth v θ t)
    (D.radialExpansion_sized v θ t) hφ.compact (test_size T u) (test_order hφ) r₁

include H in
/-- The remainder against a test. -/
theorem Split.rest_test (hφ : Tests block₂ (D.cut v θ t) φ u) :
    ‖∫ y, ((D.cut v θ t).J y : ℂ) * ⟪D.radialRest v θ t U Z y,φ y⟫_ℂ‖ ≤
      2*restCost K*(10*(K*η)) * (4*(|expansionCost K prof| * η) + splitCost T prof * η +
        10*(K*η)*(splitCost T prof * η)) * (orderCost block₂ T.C * ‖u‖) :=
  H.rest_integral v θ t (H.components_order v θ t).1 (test_order hφ)
    (mul_nonneg (splitCost_nonneg T prof) D.size.1) (test_size T u)

variable (D v θ t) in
/-- The curvature part of the commutator in the pairing. -/
def curvaturePair (w φ : X → W₂) (y : X) : ℂ :=
  ∑ i, (((D.cut v θ t).J y * (D.sheet v θ t).curl y i : ℝ) : ℂ) * ⟪curlMap i (w y),φ y⟫_ℂ

include H in
/-- The curvature against a test. -/
theorem Split.curvature_test (hφ : Tests block₂ (D.cut v θ t) φ u) :
    Continuous (D.curvaturePair v θ t
      (fun y => D.components v θ U Z (t.val,y)) φ) ∧
    ‖∫ y, D.curvaturePair v θ t
      (fun y => D.components v θ U Z (t.val,y)) φ y‖ ≤
        curvatureCost K * (splitCost T prof * η) * η * (graphCost T.C * ‖u‖) := by
  obtain ⟨M,hM⟩ := T.second (D.plane v θ t) D.small_c
  have h := curvature_integral hM.graph hφ (H.components_order v θ t).1
    (mul_nonneg (splitCost_nonneg T prof) D.size.1) (H.components_order v θ t).2
  exact ⟨continuous_finsetSum _ fun i _ => h.1 i,h.2⟩

include H in
/-- The three parts of the right side in the pairing. -/
theorem Split.radial_split (φ : X → W₂) (y : X) :
    ((D.cut v θ t).J y : ℂ) * ⟪shifted (D.cut v θ t) (D.radialU U Z v θ t) y,φ y⟫_ℂ =
      ((D.cut v θ t).J y : ℂ) * ⟪D.radialRest v θ t U Z y,φ y⟫_ℂ + D.sourcePair v θ t φ y -
        D.curvaturePair v θ t
          (fun y => D.components v θ U Z (t.val,y)) φ y := by
  refine Transverse.pairing_split (z := fun i => curlMap i (D.components v θ U Z (t.val,y)))
    (k := (D.sheet v θ t).curl y) ((D.cut v θ t).J y) ?_
  have e (i : Fin 2) : (D.sheet v θ t).curl y i • block₂.row i (block₂.S
      (D.components v θ U Z (t.val,y))) = ((D.sheet v θ t).curl y i : ℂ) •
        curlMap i (D.components v θ U Z (t.val,y)) := rfl
  rw [H.radialU_equation v θ t y,radialRest,Finset.sum_congr rfl fun i _ => e i]
  abel

include H in
/-- The right side of the radial equation against a compact smooth test. -/
theorem Split.radial_test (hφ : Tests block₂ (D.cut v θ t) φ u) :
    ‖∫ y, ((D.cut v θ t).J y : ℂ) * ⟪shifted (D.cut v θ t) (D.radialU U Z v θ t) y,φ y⟫_ℂ‖ ≤
      testCost T prof * η * ‖u‖ := by
  have h₁ := H.rest_test hφ
  obtain ⟨c₂,h₂⟩ := source_test hφ
  obtain ⟨c₃,h₃⟩ := H.curvature_test hφ
  have hd := (H.radialU_domain v θ t).smooth
  have c₀ : Continuous (shifted (D.cut v θ t) (D.radialU U Z v θ t)) :=
    (block₂.expr_smooth _ hd).continuous.add (hd.continuous.const_smul Complex.I)
  have c₁ : Continuous fun y => ((D.cut v θ t).J y : ℂ) *
      ⟪shifted (D.cut v θ t) (D.radialU U Z v θ t) y,φ y⟫_ℂ :=
    (Complex.continuous_ofReal.comp (D.plane v θ t).J_smooth.continuous).mul
      (c₀.inner hφ.smooth.continuous)
  have z {y : X} (hy : y ∉ tsupport φ) (w : W₂) : ⟪w,φ y⟫_ℂ = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hy,inner_zero_right]
  have k₁ := HasCompactSupport.intro hφ.compact fun y hy =>
    mul_eq_zero_of_right ((D.cut v θ t).J y : ℂ)
      (z hy (shifted (D.cut v θ t) (D.radialU U Z v θ t) y))
  have k₂ : HasCompactSupport (D.sourcePair v θ t φ) := .intro hφ.compact fun y hy =>
    mul_eq_zero_of_right _ (z hy _)
  have k₃ : HasCompactSupport (D.curvaturePair v θ t
      (fun y => D.components v θ U Z (t.val,y)) φ) := .intro hφ.compact fun y hy =>
    Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (z hy _)
  refine (Transverse.split_integral (H.radial_split φ) (c₁.integrable_of_hasCompactSupport k₁)
    (c₂.integrable_of_hasCompactSupport k₂) (c₃.integrable_of_hasCompactSupport k₃)
      h₁ h₂ h₃).trans ?_
  have hK := D.K_pos.le
  have hR : 0 ≤ restCost K := by
    have := blockCost_nonneg
    unfold restCost
    positivity
  exact Transverse.cost_sum hR hK (abs_nonneg _) (splitCost_nonneg T prof)
    (orderCost_pos block₂ T.C).le D.curvatureCost_nonneg (zero_le_one.trans graphCost_one)
      D.size.1 D.size.2 (norm_nonneg u)

variable (v θ t)

include H in
/-- The derivative `D_{bN}U` is bounded in `L²` on every cut. -/
theorem Split.radialU_norm : eLpNorm (D.radialU U Z v θ t) 2 (D.cut v θ t).area ≤
    ENNReal.ofReal (testCost T prof * graphCost T.C * η) := by
  obtain ⟨M,hM⟩ := T.second (D.plane v θ t) D.small_c
  have hd := H.radialU_domain v θ t
  let z : Massive.Area (D.cut v θ t) W₂ := hd.shifted_memLp.toLp _
  have hz : ⇑z =ᵐ[(D.cut v θ t).area] shifted (D.cut v θ t) (D.radialU U Z v θ t) :=
    hd.shifted_memLp.coeFn_toLp
  have h₁ : M.pivotInverse M.plus z = D.inverse v θ t z :=
    D.inverse_unique v θ (hM.graph.inverse M.plus z).1
  have h₂ : ‖M.pivotInverse M.plus z‖ ≤ testCost T prof * η * graphCost T.C := by
    refine Transverse.inverse_le hM.graph (fun φ u hφ => ?_)
      (mul_nonneg D.testCost_nonneg D.size.1)
    refine le_of_eq_of_le (congrArg norm ?_) (H.radial_test hφ)
    rw [L2.inner_def,← area_integral]
    refine integral_congr_ae ?_
    filter_upwards [hz,hφ.value] with y h h'
    exact congrArg₂ (fun a c : W₂ => ⟪a,c⟫_ℂ) h h'
  rw [h₁,← hd.eq_inverse hz] at h₂
  have h₃ : eLpNorm (⇑hd.cls) 2 (D.cut v θ t).area = ‖hd.cls‖ₑ := (Lp.enorm_def _).symm
  rw [← eLpNorm_congr_ae hd.cls_ae,h₃,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h₂.trans_eq (by ring))

variable (D U Z) in
/-- The components along a cut of the normal derivative `D_NU` for `U = (X,V)` and `Z = iV`. Only
the values of the fields at the time `t` enter. -/
def normalU : X → W₂ := (D.sheet v θ t).skew
  (fun p => D.phase.DP θ (fun q => D.at U t q θ) p (D.phase.N p θ))
    fun p => D.phase.DP θ (fun q => D.at Z t q θ) p (D.phase.N p θ)

variable (D U Z) in
/-- `D_{bN}U = bD_NU`. -/
theorem radialU_eq (y : X) : D.radialU U Z v θ t y =
    (D.phase.b ((D.sheet v θ t).Φ y) θ : ℂ) • normalU D U Z v θ t y := by
  have h {r : ℕ} (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) (p : ℝ × Space) :
      D.phase.DP θ F p (radial D.phase θ p) = D.phase.b p θ • D.phase.DP θ F p (D.phase.N p θ) := by
    let Q : (ℝ × Space) →L[ℝ] (ℝ × Space) [×r]→L[ℝ] ℝ :=
      (AngularGeometry.PositivePhase.pullL (D.phase.proj p θ)).comp
        (D.slab.covT p fun p' => AngularGeometry.pull (D.phase.proj p' θ) (F p'))
    exact map_smul Q _ _
  rw [normalU,Sheet.skew,← Sheet.skewPair_real_smul,← h,← h]
  rfl

/-- The constant of the normal derivative. It depends on `K` and the fixed profiles only. -/
def transverseCost (T : Thresholds K) (prof : Heat.Profiles) : ℝ :=
  K * (testCost T prof * graphCost T.C)

theorem transverseCost_nonneg (D : Prepared K T prof S h η) : 0 ≤ transverseCost T prof :=
  mul_nonneg D.K_pos.le (mul_nonneg D.testCost_nonneg (zero_le_one.trans graphCost_one))

include H in
/-- The normal derivative is bounded in `L²` on every cut. -/
theorem Split.normalU_norm : eLpNorm (normalU D U Z v θ t) 2 (D.cut v θ t).area ≤
    ENNReal.ofReal (transverseCost T prof * η) := by
  have hK := D.K_pos
  have h₁ (y : X) : ‖normalU D U Z v θ t y‖ ≤ K * ‖D.radialU U Z v θ t y‖ := by
    have hb := (D.lapse_range v θ t y).1
    have hb₀ : 0 < D.phase.b ((D.sheet v θ t).Φ y) θ := (inv_pos.mpr hK).trans_le hb
    rw [radialU_eq,norm_smul,Complex.norm_real,Real.norm_of_nonneg hb₀.le,← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    calc (1:ℝ) = K * K⁻¹ := (mul_inv_cancel₀ hK.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hK.le
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall h₁) 2).trans
    ((mul_le_mul_right (H.radialU_norm v θ t) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hK.le,transverseCost,mul_assoc K]

include H in
/-- The normal derivative of the first field is symmetric and trace-free. -/
theorem Split.normal_stf (x : Space) : (D.phase.jet (t.val,x) θ).stf
    (D.phase.DP θ (fun q => D.at U t q θ) (t.val,x) (D.phase.N (t.val,x) θ)) =
      D.phase.DP θ (fun q => D.at U t q θ) (t.val,x) (D.phase.N (t.val,x) θ) := by
  have hu := (H.fields t).1
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h₁ := DP_stf (P := D.phase) (p := (t.val,x)) t.property hθ hu (D.phase.N (t.val,x) θ)
  exact h₁.symm.trans (DP_slice t.property hθ
    (hu.stf.smooth.comp (IsManifold.chart_mem_maximalAtlas θ) (preferred_angle hθ))
    (hu.smooth.comp (IsManifold.chart_mem_maximalAtlas θ) (preferred_angle hθ))
    (fun x => H.at_stf t x θ) rfl)

include H in
/-- The components of the normal derivative have its fibre norm. -/
theorem Split.normalU_size (y : X) : ‖normalU D U Z v θ t y‖ ^ 2 =
    D.phase.size ((D.sheet v θ t).Φ y) θ (D.phase.DP θ (fun q => D.at U t q θ)
        ((D.sheet v θ t).Φ y) (D.phase.N ((D.sheet v θ t).Φ y) θ)) ^ 2 +
      D.phase.size ((D.sheet v θ t).Φ y) θ (D.phase.DP θ (fun q => D.at Z t q θ)
        ((D.sheet v θ t).Φ y) (D.phase.N ((D.sheet v θ t).Φ y) θ)) ^ 2 :=
  (congrArg (· ^ 2) ((D.sheet v θ t).skewPair_norm y)).trans ((D.sheet v θ t).pair_norm_sq y
    (DP_pull t.property (mem_univ θ) _ _) (H.normal_stf θ t ((D.sheet v θ t).κ y)))

end Prepared

/-- Lemma `st:fd116-2:transverse`. One constant for `K` and the profiles bounds the normal
derivative of the split in `L²` on all cuts of all prepared families. -/
theorem transverse {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) : ∃ C : ℝ, 0 < C ∧
    ∀ {S h η : ℝ} (D : Prepared K T prof S h η)
      {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
      {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ}, D.Split U Z → ∀ (v : ℝ) (θ : Sphere),
        (⨆ t : Time S, eLpNorm (Prepared.normalU D U Z v θ t) 2 (D.cut v θ t).area) ≤
          ENNReal.ofReal (C*η) := by
  refine ⟨|Prepared.transverseCost T prof| + 1,by positivity,fun D _ _ H v θ =>
    iSup_le fun t => (H.normalU_norm v θ t).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    D.size.1

end Curvature.Optical.MassiveShear
