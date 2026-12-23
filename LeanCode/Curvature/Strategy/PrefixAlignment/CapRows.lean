import Curvature.Strategy.FaceRecords.Broad.CapTurn
import Curvature.Strategy.PrefixAlignment.Background
import Curvature.Strategy.Provisional.Frame.Branch

/-!
# The cap and angular rows of prefix alignment

For Lemma `st:fd152-4:alignment`. The cap bounds give the rows of the null lapse, of the normal and
of its round Hessian on the initial slice, and the comparison of the graph labels bounds the slope
of the initial graph. The half norm of `C_v = Π(d_ωχ[v])Π` on the cap of a planar setting is the
first term of the angular cap row in the graph labels. Pointwise suprema over the faces give the
suprema over the slab and in the labels.
-/

open Filter MeasureTheory Module Set
open scoped Curvature.Optical.Slab ContDiff ENNReal Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.Alignment (FaceSetting faceHalf faceSup)
open Optical.AngularGeometry (direction)
open Optical.Bootstrap.CapFields (half)
open Optical.InitialCap (pull)
open Optical.Lapse (slab)
open Optical.NormalData (Event Sign)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D K : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ}

/-! ### The pointwise rows on the initial slice -/

section Pointwise
variable {L : LabelCharts h} {p : Heat.Profiles} {a C : ℝ} (B : CapBounds L p a C) (σ : Sign)
  (θ : Sphere) (x : Space)
include B

theorem CapBounds.normal_row :
    |T.b σ (0,x) θ - 1| + ‖T.V σ (0,x) θ - σ.val • θ.val‖ ≤ C * a := by
  refine le_trans ?_ (B.first σ θ x)
  exact add_le_add_left ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (le_add_of_nonneg_right (abs_nonneg _))) _

theorem CapBounds.hessian_row : ‖PhaseSlab.roundH (fun ν => T.V σ (0,x) ν) θ‖ ≤ C :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (B.second σ θ x)

end Pointwise

/-- The slope of the initial graph over `ω^⊥`. A tangent of the section with `g`-length at most
`√D|e|` has Euclidean length at most `√(ΛD)|e|`. -/
theorem LabelCharts.graph_slope (L : LabelCharts h) {σ : Sign} {θ : Sphere}
    (hC : (L.graphChart σ θ).Comparison D) (c : ℝ) (y : R₂) :
    ‖fderiv ℝ (fun y => ⟪θ.val,L.graph σ θ 0 (c,y)⟫) y‖ ≤ √(Λ*D) := by
  have hΛ := zero_lt_one.trans_le h.one
  have hd := (((L.graphChart σ θ).section_smooth c).differentiable (by simp) y).hasFDerivAt
  have he : fderiv ℝ (fun y => ⟪θ.val,L.graph σ θ 0 (c,y)⟫) y =
      (innerSL ℝ θ.val).comp (fderiv ℝ (fun y : R₂ => (L.graphChart σ θ).X (0,(c,y))) y) :=
    ((innerSL ℝ θ.val).hasFDerivAt.comp y hd).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun e => ?_
  set v := spatialDeriv (L.graphChart σ θ).X (0,(c,y)) (0,e) with hv
  have h₁ : ‖v‖ ^ 2 ≤ Λ * D * ‖e‖ ^ 2 := by
    have h₂ := (h.comparison 0 (zero_time T) ((L.graphChart σ θ).X (0,(c,y))) v).1
    have h₃ := (hC 0 (zero_time T) (c,y) (0,e)).2
    have h₄ : (L.graphChart σ θ).metric (0,(c,y)) (0,e) (0,e) =
        T.slab.slice (0,(L.graphChart σ θ).X (0,(c,y))) v v := rfl
    rw [h₄] at h₃
    have h₅ : Λ⁻¹ * ‖v‖ ^ 2 ≤ D * ‖e‖ ^ 2 := (h₂.trans h₃).trans_eq (by simp)
    calc ‖v‖ ^ 2 = Λ * (Λ⁻¹ * ‖v‖ ^ 2) := by field_simp
      _ ≤ Λ * (D * ‖e‖ ^ 2) := mul_le_mul_of_nonneg_left h₅ hΛ.le
      _ = _ := by ring
  rw [he]
  change ‖⟪θ.val,fderiv ℝ (fun y : R₂ => (L.graphChart σ θ).X (0,(c,y))) y e⟫‖ ≤ _
  rw [(L.graphChart σ θ).section_fderiv,← hv]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_eq_of_mem_sphere θ,one_mul,← Real.sqrt_sq (norm_nonneg e),
    ← Real.sqrt_mul' _ (sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le h₁

/-! ### The half norm of the angular derivative of the shear -/

/-- A bilinear form on the initial section in the graph labels. -/
theorem LabelCharts.section_bilinear (L : LabelCharts h) (σ : Sign) (θ : Sphere) (c : ℝ)
    {B : Space → Chart.Form Space} {F : SlotField 2}
    (hB : ∀ x X Y, B x X Y = F (0,x) fun i => (0,![X,Y] i)) (y : R₂) :
    (L.capSection σ θ c).bilinear B y = (L.graphChart σ θ).planeField c F (0,y) := by
  refine form_ext Sharp.Frame.basis fun w => ?_
  refine (FixedFace.form_bilinear _ _).trans ?_
  rw [(L.graphChart σ θ).form_planeField]
  change B ((L.capSection σ θ c).X y) (fderiv ℝ (L.capSection σ θ c).X y _)
    (fderiv ℝ (L.capSection σ θ c).X y _) = _
  rw [hB,L.capSection_tangent,L.capSection_tangent,L.capSection_X]
  refine congrArg (F _) (funext fun i => ?_)
  fin_cases i <;> rfl

section Half
variable {o : T.slab.Oriented} {L : PrefixLabels h o} (H : L.Comparison D) {σ : Sign} {θ : Sphere}
  {c : ℝ} (Q : (L.graphChart σ θ).PlanarSetting c K)
include H

/-- The half norm on the cap of a planar setting is the one of the plane of the graph labels. -/
theorem FaceChart.PlanarSetting.half_eq {k : ℕ} (G : R₂ → Tensor R₂ 0 k) :
    Planar.fractional Q.A.initialLeaf (1/2) G = half ((L.branch H σ θ).P₀ c) G := by
  refine Bootstrap.same_graph Q.A.initialLeaf (Bootstrap.Root.leaf ((L.branch H σ θ).P₀ c))
    (funext fun y => ?_) (funext fun y => Basis.eq_of_apply_eq fun i => ?_) G (1/2)
  · refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    exact (Q.metric 0 (zero_time T) y v w).trans
      (L.branch_metric H σ θ c (z := (0,y)) ⟨zero_time T,mem_univ _⟩ v w).symm
  · ext j
    exact (Q.cap y i j).trans (L.branch_frame H σ θ c y i j).symm

/-- The half norm of `C_v` on the cap. -/
theorem CapBounds.shear_half {p : Heat.Profiles} {a C : ℝ} (B : CapBounds L.toLabelCharts p a C)
    {v : planeAt θ} (hv : ‖v‖ = 1) : faceHalf (FaceSetting.ofPlanar Q) (chiTurnField T σ θ v) ≤
      ENNReal.ofReal (C*a) := by
  have h₁ := (B.rows σ θ c ((L.branch H σ θ).P₀ c) (L.branch_plane H σ θ c)).angular v hv
  refine le_trans (le_of_eq ?_) ((le_self_add.trans le_self_add).trans h₁)
  refine (Q.half_eq H _).trans (congrArg (half _) (funext fun y => Eq.symm ?_))
  exact L.section_bilinear σ θ c (fun x X Y => chiTurn_array T σ θ v x X Y) y

end Half

/-! ### Suprema on the faces -/

theorem FaceChart.faceSup_le {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ) (c : ℝ)
    (f : Event → ℝ) : faceSup C c f ≤ pointSup T σ θ c S f :=
  iSup₂_le fun q hq => le_iSup₂_of_le (f := fun p (_ : p ∈ faceSet T σ θ c S) =>
    ENNReal.ofReal |f p|) (C.face c q) (C.face_mem le_rfl hq.1) le_rfl

/-- Every point of the slab lies on a face. -/
theorem le_of_pointSup {σ : Sign} {θ : Sphere} {f : Event → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ c, pointSup T σ θ c S f ≤ ENNReal.ofReal C) {q : Event} (hq : q ∈ slab S) :
    f q ≤ C := by
  have h₁ := (le_iSup₂_of_le (f := fun p (_ : p ∈ faceSet T σ θ (T.v σ q θ) S) =>
    ENNReal.ofReal |f p|) q ⟨hq.1,rfl⟩ le_rfl).trans (hf (T.v σ q θ))
  exact (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff hC).mp h₁)

end Curvature.Strategy.Provisional
