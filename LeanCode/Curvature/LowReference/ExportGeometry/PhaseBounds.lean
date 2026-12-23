import Curvature.LowReference.ExportGeometry.Phases

/-!
# The bounds of the exported phases

For `st:fd180-6:geometry`, item (R3). The chart `v_σ^q ω + ∇̸v_σ^q` of a leaf is the slice chart
`(u_σ,d_ωu_σ)` in the labels followed by the isometry `(a,ξ) ↦ qσ(aω + ξ♯)`. So the metric error δ
of the slice chart gives the comparison two for `δ ≤ 1/2`. The null lapse, its round gradient and
the Gram form of the angular derivatives of the normal are those of `u_σ`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.LowReference.ExportGeometry

open Angular (Sphere)
open Export (planeLabel)
open Harmonic (X)
open Optical (PhaseSpace)
open Optical.NormalizedPhase (raiseLabel)

local notation "S₃" => 𝓘(ℝ,X)

section Chart

variable (θ : Sphere) {r : ℝ} (hr : r * r = 1)

/-- The isometry `(a,ξ) ↦ r(aω + ξ♯)` of the labels with the space, for `r = ±1`. -/
def signedLabel : PhaseSpace θ ≃L[ℝ] X :=
  ((raiseLabel θ).trans (planeLabel θ)).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r (left_ne_zero_of_mul_eq_one hr)))

theorem signedLabel_apply (y : PhaseSpace θ) :
    signedLabel θ hr y = r • planeLabel θ (raiseLabel θ y) := rfl

theorem signedLabel_norm (y : PhaseSpace θ) : ‖signedLabel θ hr y‖ = ‖y‖ := by
  have h : |r| = 1 := abs_eq_abs.mpr (mul_self_eq_one_iff.mp hr) |>.trans abs_one
  rw [signedLabel_apply,norm_smul,Real.norm_eq_abs,h,one_mul,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]

/-- The metric of a leaf in a chart which factors through the labels. -/
theorem chart_metric {L : Type*} [TopologicalSpace L] [ChartedSpace X L] [IsManifold S₃ ∞ L]
    {γ : BilinearField S₃ L} (l : X ≃ₘ^∞⟮S₃,S₃⟯ L) (e : X ≃ₘ^∞⟮S₃,S₃⟯ X) {G : BilinearField S₃ X}
    (hG : inducedField S₃ S₃ l γ = G) (y v : X) :
    inducedField S₃ S₃ (l.symm.trans e).symm γ y v v =
      G (e.symm y) (fderiv ℝ e.symm y v) (fderiv ℝ e.symm y v) := by
  subst hG
  have h : mfderiv S₃ S₃ (l.symm.trans e).symm y =
      (mfderiv S₃ S₃ l (e.symm y)).comp (mfderiv S₃ S₃ e.symm y) :=
    mfderiv_comp y (l.contMDiff.mdifferentiableAt (by simp))
      (e.symm.contMDiff.mdifferentiableAt (by simp))
  have hv : mfderiv S₃ S₃ (l.symm.trans e).symm y v =
      mfderiv S₃ S₃ l (e.symm y) (fderiv ℝ e.symm y v) := by
    rw [h,mfderiv_eq_fderiv]
    rfl
  rw [inducedField_apply,hv]
  rfl

end Chart

end Curvature.LowReference.ExportGeometry

namespace Curvature.LowReference.Selected.SelectedProduct

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere identifyPlane planeAt tangentIncl)
open Bel (ChartPoint)
open Dispersive (angularD angularGradient_norm)
open Export
open ExportGeometry
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical (PhaseSpace)
open Optical.NormalizedPhase (roundLabel)
open Registration.UnitTime (domain sign)
open Strategy (Sign)
open Strategy.Provisional (PhasePair isometry_comparison normal_angle)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P}
    (R : SelectedProduct.{u} N D 1) (b : Bool) (σ : Sign)

/-- Every point of the spacetime has labels. -/
theorem exists_coords (q : R.M) : ∃ z ∈ Optical.Lapse.slab 1, R.slab.coords R.label z = q := by
  obtain ⟨s,x,h⟩ := R.exists_label true q
  have hz : ((sign true * s.val,x) : ChartPoint) ∈ Optical.Lapse.slab 1 :=
    ⟨(domain_iff true s.val).mp s.property,mem_univ x⟩
  exact ⟨_,hz,(R.coords_eq hz).trans ((R.exported_value true s x).symm.trans h)⟩

variable {Q : PhasePair (R.slab.framed R.label)}
    (hQ : ∀ (σ : Sign) (z : ChartPoint) (θ : Sphere),
      Q.u σ (z.1,z.2,θ) = R.spacePhases.u σ (R.slab.coords R.label z,θ))
include hQ

/-- The chart of the leaf at `τ` is the slice chart at `qτ` followed by an isometry. -/
theorem exported_chart (θ : Sphere) (s : domain b) {e : X ≃ₘ[ℝ] PhaseSpace θ}
    (he : ∀ x, e x = WithLp.toLp 2 (Q.u σ (sign b * s.val,x,θ),
      angularD (fun ν => Q.u σ (sign b * s.val,x,ν)) θ)) :
    (R.exportedPhase b σ).chart θ s = ((R.exported b).label s).symm.trans
      (e.trans (signedLabel θ (factor_square b σ)).toDiffeomorph) := by
  have hs : sign b * s.val ∈ Icc (0:ℝ) 1 := (domain_iff b s.val).mp s.property
  have h₁ : (R.exists_exportChart b σ θ s).choose =
      e.trans (signedLabel θ (factor_square b σ)).toDiffeomorph := Diffeomorph.ext fun x => by
    have hz : ((sign b * s.val,x) : ChartPoint) ∈ Optical.Lapse.slab 1 := ⟨hs,mem_univ x⟩
    have hv (ν : Sphere) : Q.u σ (sign b * s.val,x,ν) =
        R.spacePhases.u σ (R.F (sign b * s.val,x),ν) :=
      (hQ σ (sign b * s.val,x) ν).trans
        (congrArg (fun q => R.spacePhases.u σ (q,ν)) (R.coords_eq hz))
    have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) (fun ν => Q.u σ (sign b * s.val,x,ν)) θ := by
      have h := (Coarea.scalar_contMDiff (R.spacePhases.smooth σ)).comp
        ((contMDiff_const (c := R.F (sign b * s.val,x))).prodMk (contMDiff_id (I := 𝓡 2)))
      exact (h.mdifferentiable (by simp) θ).congr_of_eventuallyEq (.of_forall hv)
    refine ((R.exists_exportChart b σ θ s).choose_spec x).trans ?_
    change _ = signedLabel θ (factor_square b σ) (e x)
    rw [signedLabel_apply,he,planeLabel_raise (fun ν => Q.u σ (sign b * s.val,x,ν)) _ hd]
    simp only [hv]
    rfl
  letI := (R.toExport b).charts (t := R.t)
  letI := (R.toExport b).manifold (t := R.t)
  refine Eq.trans ?_ (congrArg (fun l => Diffeomorph.trans (Diffeomorph.symm l) _)
    (R.exported_label b s).symm)
  exact congrArg (((R.export_physical b).slice s).symm.trans ·) h₁

omit hQ in
/-- The unit normal `N_σ` is a smooth function of the angle. -/
theorem unit_differentiable {z : ChartPoint} (hz : z ∈ Optical.Lapse.slab 1) (θ : Sphere) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ,X) (Q.unitNormal σ z) θ := by
  have hv := R.slab.framed_vacuum R.label
  have hm := R.slab.framed_maximal R.label
  have h := (normal_angle (Q.transported le_rfl hv hm) σ hz.1 θ).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have he : Q.unitNormal σ z = fun ν => σ.val • (Q.transported le_rfl hv hm).V σ z ν :=
    funext fun ν => Q.unitNormal_eq σ le_rfl hv hm hz.1 ν
  rw [he]
  exact h.const_smul σ.val

/-- **(R3)** for the export, from the slice charts and the angular defects of `u_σ`. -/
theorem exportedPhase_bounds {C δ η : ℝ} (hC : 2 ≤ C) (hδ : δ ≤ 1/2) (hη : δ ≤ C * η)
    (hc : ∀ θ : Sphere, ∀ t ∈ Icc (0:ℝ) 1, ∃ e : X ≃ₘ[ℝ] PhaseSpace θ,
      (∀ x, e x = WithLp.toLp 2
        (Q.u σ (t,x,θ),angularD (fun ν => Q.u σ (t,x,ν)) θ)) ∧
      ∀ y Y Z, |(R.slab.framed R.label).g (t,e.symm y) (fderiv ℝ e.symm y Y)
        (fderiv ℝ e.symm y Z) - roundLabel Y Z| ≤ δ * ‖Y‖ * ‖Z‖)
    (ha : ∀ z : ChartPoint, z.1 ∈ Icc (0:ℝ) 1 → ∀ θ : Sphere,
      |Q.nullLapse σ z θ - 1| + ‖angularD (Q.nullLapse σ z) θ‖ +
        ‖Q.normalGram σ z θ - innerSL ℝ‖ ≤ δ) :
    (R.exportedPhase b σ).Bounds C η where
  metric θ s y v := by
    have hs : sign b * s.val ∈ Icc (0:ℝ) 1 := (domain_iff b s.val).mp s.property
    obtain ⟨e,he,hm⟩ := hc θ _ hs
    have h := isometry_comparison (G := fun x => (R.slab.framed R.label).g (sign b * s.val,x))
      (signedLabel θ (factor_square b σ)) e (signedLabel_norm θ _) hδ hm y v
    have h₁ : C⁻¹ * ‖v‖^2 ≤ 2⁻¹ * ‖v‖^2 := mul_le_mul_of_nonneg_right
      (inv_anti₀ two_pos hC) (sq_nonneg _)
    have h₂ : 2 * ‖v‖^2 ≤ C * ‖v‖^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    rw [R.exported_chart b σ hQ θ s he,chart_metric _ _
      (R.exported_match b R.label_prefix s).metric]
    exact ⟨h₁.trans h.1,h.2.trans h₂⟩
  lapse θ q := by
    obtain ⟨z,hz,rfl⟩ := R.exists_coords q
    have hb : (fun ν => (R.exportedPhase b σ).b ν (R.slab.coords R.label z)) = Q.nullLapse σ z :=
      funext fun ν => R.exported_null b σ hQ hz ν
    have h := ha z hz.1 θ
    have h₀ := ContinuousLinearMap.opNorm_nonneg (Q.normalGram σ z θ - innerSL ℝ)
    have h₁ : ‖Registration.angularGradient (Q.nullLapse σ z) θ‖ =
        ‖angularD (Q.nullLapse σ z) θ‖ := by
      rw [angularGradient_plane,← angularGradient_norm]
      rfl
    refine le_trans (le_of_eq ?_) ((by linarith : |Q.nullLapse σ z θ - 1| +
      ‖angularD (Q.nullLapse σ z) θ‖ ≤ δ).trans hη)
    refine congrArg₂ (· + ·) (congrArg (|· - 1|) (congrFun hb θ)) ?_
    exact (congrArg (fun f => ‖Registration.angularGradient f θ‖) hb).trans h₁
  gram θ q v w := by
    obtain ⟨z,hz,rfl⟩ := R.exists_coords q
    have h := ha z hz.1 θ
    have h₀ : ‖Q.normalGram σ z θ - innerSL ℝ‖ ≤ C * η := by
      have h₁ := abs_nonneg (Q.nullLapse σ z θ - 1)
      have h₂ := norm_nonneg (angularD (Q.nullLapse σ z) θ)
      linarith
    have hg := R.exported_gram b σ hQ hz θ (R.unit_differentiable σ hz θ) v w
    refine (congrArg (|· - ⟪tangentIncl θ v,tangentIncl θ w⟫|) hg).trans_le ?_
    refine ((Q.normalGram σ z θ - innerSL ℝ).le_opNorm₂ (identifyPlane θ v)
      (identifyPlane θ w)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
      (norm_nonneg _)

end Curvature.LowReference.Selected.SelectedProduct
