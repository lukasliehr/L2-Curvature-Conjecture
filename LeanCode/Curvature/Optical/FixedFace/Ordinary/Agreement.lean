import Curvature.Optical.FixedFace.Ordinary.Represent
import Curvature.Optical.Negative.Rows

/-!
# The signed connection fields on the slab

For `st:fd109-2:ordinary-data`. On the open product the signed fields `χ`, `χ̲`, `k_P`, `κ`, `v`,
`κ̄`, `ζ`, `ζ̲`, `δ`, `q`, `d`, `ν`, `τ`, `χ̂`, `μ` and `B b` of the phase U are the fields of the
slab that define the norms of the ordinary fixed face data. Each tensor is compared on the screen
parts of its arguments, so the slab fields give the smooth extensions to both caps.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open AngularGeometry (one one_apply two two_apply)
open AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Projection
open Tensor (oneFormEquiv)
open scoped NormalFoliation

local notation "𝓐" => 𝓘(ℝ,ℝ × ChartSpace)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K)

private theorem neg_bilinear {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : Tensor W 0 2) (x y : W) : Optical.bilinear (-F) x y = -Optical.bilinear F x y := by
  rw [bilinear_apply,bilinear_apply,value,map_neg]

private theorem sub_bilinear {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F G : Tensor W 0 2) (x y : W) : Optical.bilinear (F-G) x y =
      Optical.bilinear F x y - Optical.bilinear G x y := by
  rw [bilinear_apply,bilinear_apply,bilinear_apply,value,map_sub]

section Pointwise

variable (q : Interior B) (X Y : TangentSpace 𝓐 q)

theorem interior_second (x y : ChartSpace) :
    B.product.ambient.second q.1 q.2 x y = B.product.k (slabPoint q) x y :=
  B.product.ambient_second q.1 q.2 x y

theorem signed_chi_apply : letI := tangent_finite 𝓐 q
    Optical.bilinear (C.signed.chi q) X Y = C.nullForm (slabPoint q) (C.screenPart (slabPoint q) X)
      (C.screenPart (slabPoint q) Y) := by
  letI := tangent_finite 𝓐 q
  refine (C.signed.phase.chi_apply q X Y).trans ?_
  rw [interior_metric,interior_derivative C.L_contDiff C.signed_L,signed_proj,signed_proj]
  rfl

theorem signed_kP_apply : letI := tangent_finite 𝓐 q
    Optical.bilinear (C.signed.kP q) X Y = B.product.k (slabPoint q) (C.screenPart (slabPoint q) X)
      (C.screenPart (slabPoint q) Y) := by
  letI := tangent_finite 𝓐 q
  rw [Negative.kP,Pi.neg_apply,neg_bilinear,C.signed.screen.second_apply,interior_metric,
    interior_derivative (smooth_T B).smooth interior_T,signed_proj,signed_proj,
    B.product_k]
  rfl

theorem signed_kappa_apply : oneFormEquiv _ (C.signed.kappa q) X =
    C.kappa (slabPoint q) (C.screenPart (slabPoint q) X) := by
  rw [Negative.kappa,Pi.neg_apply,map_neg,LinearMap.neg_apply,ScreenField.lower_apply,
    SmoothMetric.cov,interior_metric,
    interior_derivative (smooth_T B).smooth interior_T,signed_proj,signed_V,
    kappa,B.product_k]
  rfl

theorem signed_logn (W : ChartPoint) : mvfderiv 𝓐 (Real.log ∘ B.product.ambient.lapseValue) q W =
    fderivWithin ℝ (fun y => Real.log (B.n y)) (Lapse.slab S) (slabPoint q) W :=
  interior_diff (B.lapse_smooth.log fun _ hz => (B.n_pos hz).ne') q W

theorem signed_logb (W : ChartPoint) : mvfderiv 𝓐 (Real.log ∘ C.signed.b) q W =
    fderivWithin ℝ (fun y => Real.log (b B C.U y)) (Lapse.slab S) (slabPoint q) W := by
  rw [show Real.log ∘ C.signed.b = fun q : Interior B =>
    (fun y => Real.log (b B C.U y)) (slabPoint q) from
      funext fun q => congrArg Real.log (C.signed_b q)]
  exact interior_diff C.log_b_smooth q W

theorem signed_v_apply : oneFormEquiv _ (C.signed.v q) X =
    acceleration B (slabPoint q) (C.screenPart (slabPoint q) X) := by
  rw [Negative.v,ScreenField.dP_apply,signed_logn,signed_proj]
  rfl

theorem signed_kappaBar_apply : oneFormEquiv _ (C.signed.kappaBar q) X =
    C.kappaBar (slabPoint q) (C.screenPart (slabPoint q) X) := by
  rw [Negative.kappaBar,Pi.sub_apply,map_sub,LinearMap.sub_apply,signed_kappa_apply,signed_v_apply]
  rfl

theorem signed_zeta_apply : oneFormEquiv _ (C.signed.zeta q) X =
    C.zeta (slabPoint q) (C.screenPart (slabPoint q) X) := by
  rw [Negative.zeta,Pi.add_apply,map_add,LinearMap.add_apply,signed_kappa_apply,
    ScreenField.dP_apply,signed_logb,signed_proj]
  rfl

theorem signed_delta : C.signed.delta q = C.delta (slabPoint q) := by
  rw [Negative.delta_eq,signed_V,interior_second]
  rfl

theorem signed_q : C.signed.q q = C.accNormal (slabPoint q) := by
  rw [Negative.q,act,signed_logn,signed_V]
  rfl

theorem signed_d : C.signed.d q = C.deltaMinus (slabPoint q) := by
  rw [Negative.d_eq,signed_delta,signed_q]
  rfl

theorem signed_nu : C.signed.nu q = C.deltaPlus (slabPoint q) := by
  rw [Negative.nu,Pi.add_apply,signed_delta,signed_q]
  rfl

end Pointwise

theorem chi_represents : C.Represents C.signed.chi fun p => two (C.nullForm p) := fun q w => by
  letI := tangent_finite 𝓐 q
  rw [value_two]
  exact C.signed_chi_apply q (w 0) (w 1)

theorem kP_represents : C.Represents C.signed.kP fun p => two (B.product.k p) := fun q w => by
  letI := tangent_finite 𝓐 q
  rw [value_two]
  exact C.signed_kP_apply q (w 0) (w 1)

theorem kappa_represents : C.Represents C.signed.kappa fun p => one (C.kappa p) := fun q w => by
  letI := tangent_finite 𝓐 q
  rw [value_one]
  exact C.signed_kappa_apply q (w 0)

theorem v_represents : C.Represents C.signed.v fun p => one (acceleration B p) := fun q w => by
  letI := tangent_finite 𝓐 q
  rw [value_one]
  exact C.signed_v_apply q (w 0)

theorem kappaBar_represents : C.Represents C.signed.kappaBar fun p => one (C.kappaBar p) :=
  fun q w => by
    letI := tangent_finite 𝓐 q
    rw [value_one]
    exact C.signed_kappaBar_apply q (w 0)

theorem zeta_represents : C.Represents C.signed.zeta fun p => one (C.zeta p) := fun q w => by
  letI := tangent_finite 𝓐 q
  rw [value_one]
  exact C.signed_zeta_apply q (w 0)

/-! ## Traces, trace free parts and the scalars -/

section Scalars

variable (q : Interior B)

/-- The screens have the orthonormal bases of the slice pairs orthogonal to V. -/
theorem signed_basis {f : Fin 2 → ChartSpace}
    (hf : ScreenPair (B.g (slabPoint q)) (V B C.U (slabPoint q)) f) :
    letI := tangent_finite 𝓐 q
    ∃ e : Basis (Fin 2) ℝ (C.signed.screen.fibre q).plane,
      (∀ i, ((e i).val : ChartPoint) = (0,f i)) ∧
      Observer.OrthoFrame (C.signed.screen.fibre q).gamma e := by
  letI := tangent_finite 𝓐 q
  let x : Fin 2 → (C.signed.screen.fibre q).plane := fun i =>
    ⟨((0,f i) : ChartPoint),(C.signed_screen q _).mpr ⟨rfl,hf.normal i⟩⟩
  have ho (i j) : (C.signed.screen.fibre q).gamma (x i) (x j) = if i = j then 1 else 0 := by
    refine Eq.trans ?_ (hf.ortho i j)
    change B.product.ambient.metric q (x i).val (x j).val = _
    rw [interior_metric]
    simp [x,Lapse.Fields.metric_apply]
  have hl : LinearIndependent ℝ x := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have h := congrArg (fun y => (C.signed.screen.fibre q).gamma y (x i)) hc
    simp only [Fin.sum_univ_two,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,ho,
      smul_eq_mul,map_zero,LinearMap.zero_apply] at h
    fin_cases i <;> simpa using h
  let e := basisOfLinearIndependentOfCardEqFinrank hl
    (by rw [C.signed.screen_rank (mem_univ q)]; rfl)
  have he (i) : e i = x i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  exact ⟨e,fun i => by rw [he],fun i j => by rw [he,he,ho]⟩

theorem exists_pair : ∃ f : Fin 2 → ChartSpace,
    ScreenPair (B.g (slabPoint q)) (V B C.U (slabPoint q)) f := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,he⟩ := C.signed.screenBasis (mem_univ q)
  have hs (i) := (C.signed_screen q (e i).val).mp (e i).property
  refine ⟨fun i => ((e i).val : ChartPoint).2,fun i => (hs i).2,fun i j => ?_⟩
  refine Eq.trans ?_ (he i j)
  change _ = B.product.ambient.metric q (e i).val (e j).val
  rw [interior_metric]
  have h : ∀ i, ((e i).val : ChartPoint) = (0,((e i).val : ChartPoint).2) := fun i =>
    Prod.ext (hs i).1 rfl
  rw [h i,h j,slice_metric]

theorem signed_tau : C.signed.tau q = C.tau (slabPoint q) := by
  letI := tangent_finite 𝓐 q
  have hp := slabPoint_mem q
  obtain ⟨f,hf⟩ := C.exists_pair q
  obtain ⟨e,he,ho⟩ := C.signed_basis q hf
  refine (C.signed.screen.trace_sum (mem_univ q) ho C.signed.chi).trans ?_
  rw [tau,C.screenTrace_pair hp hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [signed_chi_apply,he]
  exact congrArg₂ (fun x y => C.nullForm (slabPoint q) x y) (C.orth_fix (hf.normal i))
    (C.orth_fix (hf.normal i))

end Scalars

end Curvature.Optical.FixedFace.Charts
