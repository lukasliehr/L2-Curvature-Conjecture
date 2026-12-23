import Curvature.Aggregation.SignedPrefix.Basic
import Curvature.Aggregation.SignedPrefix.Frames
import Curvature.Optical.PhaseSlab.Faces

/-!
# Phases, sections, measures and charts of a signed prefix

Definition `st:zp-s136:signed-prefix`, the geometric notation. The ordered pair satisfies
`Tu₋ = |∇u₋| > 0` and `Tu₊ = -|∇u₊| < 0`, and the chosen branch `Tu = |∇u| > 0`, `b = |∇u|⁻¹`,
`N = -b∇u` and `L = T + N`. The faces are the unions of their sections, with the measures
`dV = n dt dμ_t`, `dV₀ = dt dμ_t` and `dt dA_t`. The spatial charts are diffeomorphisms onto
`ℝ × ℝ²` with first coordinate `u_ω`, and the inverse with fixed labels carries `∂_t` to `nL`.
-/

open Filter Set Manifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.SignedPrefix

open Angular (Space Sphere)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Sign plus minus)
open Optical.PhaseSlab
open TransportCap (Plane)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- The section `P_{t,v,ω} = Σ_t ∩ {u_ω = v}`. -/
abbrev cut (t v : ℝ) (θ : Sphere) : Set Space := Optical.PhaseSlab.cut X.phase t v θ

/-- The face `H_{v,ω}`, the union of the sections over `0 ≤ t ≤ S`. -/
abbrev sheet (v : ℝ) (θ : Sphere) : Set (ℝ × Space) := Optical.PhaseSlab.sheet X.phase v θ

/-- The slice measure `dμ_t` of `g_t`. -/
abbrev sliceMeasure (t : ℝ) : Measure Space := sliceVolume X.datum.slab t

/-- The induced area `dA_{t,v,ω}` of the section. -/
abbrev area (t v : ℝ) (θ : Sphere) : Measure Space := sectionArea X.phase t v θ

/-- The measure `dV = n dt dμ_t` on the slab. -/
abbrev dV : Measure (ℝ × Space) := slabVolume X.datum.slab

/-- The measure `dV₀ = dt dμ_t` on the slab. -/
abbrev dV₀ : Measure (ℝ × Space) := flatVolume X.datum.slab

/-- The measure `dt dA_{t,v,ω}` on the face `H_{v,ω}`. -/
abbrev faceMeasure (v : ℝ) (θ : Sphere) : Measure (ℝ × Space) := face X.phase v θ

theorem sheet_eq (v : ℝ) (θ : Sphere) :
    X.sheet v θ = ⋃ t ∈ Icc 0 S, (fun y => (t,y)) '' X.cut t v θ := by
  ext ⟨t,y⟩
  simp only [mem_iUnion,mem_image,Prod.mk.injEq,exists_prop]
  constructor
  · exact fun h => ⟨t,h.1,y,h.2,rfl,rfl⟩
  · rintro ⟨s,hs,z,hz,rfl,rfl⟩
    exact ⟨hs,hz⟩

/-- The integrals for the three measures, and the coarea formula `dV = dv (nb dt dA)`. -/
theorem measures {f : ℝ × Space → ℝ≥0∞} (hf : Measurable f) (θ : Sphere) :
    (∫⁻ x, f x ∂X.dV =
      ∫⁻ t in Icc 0 S, ∫⁻ y, ENNReal.ofReal (X.datum.slab.n (t,y)) * f (t,y) ∂X.sliceMeasure t) ∧
    (∫⁻ x, f x ∂X.dV₀ = ∫⁻ t in Icc 0 S, ∫⁻ y, f (t,y) ∂X.sliceMeasure t) ∧
    (∀ v, ∫⁻ x, f x ∂X.faceMeasure v θ = ∫⁻ t in Icc 0 S, ∫⁻ y, f (t,y) ∂X.area t v θ) ∧
    ∫⁻ x, f x ∂X.dV =
      ∫⁻ v, ∫⁻ x, f x * ENNReal.ofReal (X.datum.slab.n x * X.b x θ) ∂X.faceMeasure v θ :=
  ⟨lintegral_slabVolume X.datum.slab hf,lintegral_flatVolume X.datum.slab hf,
    fun v => lintegral_face X.phase hf v θ,coarea_slab X.phase (mem_univ θ) hf⟩

/-- The background `[0,S] × ℝ³`, `0 < S ≤ 1`, with the metric `-n²dt² + g_t`, `1/2 ≤ n ≤ 1`. It is
vacuum up to both time faces (`NormalSlab.ricci_zero`) and its slices are maximal. -/
theorem background : (0 < S ∧ S ≤ 1) ∧
    (∀ (x v w : ℝ × Space), X.datum.slab.metric x v w =
      -(X.datum.slab.n x) ^ 2 * v.1 * w.1 + X.datum.slab.slice x v.2 w.2) ∧
    (∀ t ∈ Icc 0 S, ∀ y, 1/2 ≤ X.datum.slab.n (t,y) ∧ X.datum.slab.n (t,y) ≤ 1) ∧
    X.datum.slab.Vacuum ∧ ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → X.datum.slab.mean x = 0 :=
  ⟨⟨X.datum.pos,X.datum.le_one⟩,X.datum.slab.metric_apply,X.lapse,
    X.datum.vacuum,X.datum.maximal⟩

variable {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S)
include hx

/-- The equations of the ordered pair, `Tu₋ = |∇u₋| > 0` and `Tu₊ = -|∇u₊| < 0`. -/
theorem ordered_pair (θ : Sphere) :
    let v : Sign → ℝ × Space → ℝ := fun s q => X.datum.u s (q.1,q.2,θ)
    (X.datum.slab.rate x (v minus) = X.datum.slab.length x (X.datum.slab.grad x (v minus)) ∧
      0 < X.datum.slab.rate x (v minus)) ∧
    X.datum.slab.rate x (v plus) = -X.datum.slab.length x (X.datum.slab.grad x (v plus)) ∧
      X.datum.slab.rate x (v plus) < 0 := by
  have h1 := X.datum.equation minus x hx θ
  have h2 := X.datum.equation plus x hx θ
  have h3 := Strategy.Provisional.gradient_pos X.datum hx x.2 minus θ
  have h4 := Strategy.Provisional.gradient_pos X.datum hx x.2 plus θ
  rw [show -(minus : Sign).val = 1 from neg_neg 1,one_mul] at h1
  rw [show -(plus : Sign).val = -1 from rfl,neg_one_mul] at h2
  exact ⟨⟨h1,h1 ▸ h3⟩,h2,h2 ▸ neg_neg_of_pos h4⟩

/-- The scalars and vectors of the chosen branch. -/
theorem optical (θ : Sphere) :
    let u := X.phase.phase θ
    X.datum.slab.rate x u = X.datum.slab.length x (X.datum.slab.grad x u) ∧
    0 < X.datum.slab.rate x u ∧ X.b x θ = (X.datum.slab.length x (X.datum.slab.grad x u))⁻¹ ∧
    X.N x θ = -(X.b x θ • X.datum.slab.grad x u) ∧
    X.L x θ = ((X.datum.slab.n x)⁻¹,X.N x θ) ∧
    X.datum.slab.slice x (X.N x θ) (X.N x θ) = 1 := by
  have h1 := X.phase.rate_eq hx (mem_univ θ)
  refine ⟨h1,X.phase.positive x hx θ (mem_univ θ),congrArg Inv.inv h1,rfl,
    Prod.ext (add_zero _) (zero_add _),?_⟩
  exact Optical.PhaseSlab.normal_unit X.phase hx (mem_univ θ)

/-- `τ` is the trace of `DL` over every orthonormal basis of the spatial screen `N^⊥`. -/
theorem tau_frame (θ : Sphere) {e : Fin 2 → ℝ × Space} (he : ScreenFrame X.phase x θ e) :
    X.tau x θ = ∑ i, X.datum.slab.metric x
      (X.datum.slab.cov x (fun q => X.L q θ) (e i)) (e i) := by
  refine (he.tau hx (mem_univ θ)).trans (Finset.sum_congr rfl fun i _ => ?_)
  have h1 : X.phase.proj x θ (e i) = e i := (mem_iff_proj X.phase hx (mem_univ θ)).mp (he.1 i)
  change X.datum.slab.metric x (X.datum.slab.cov x (fun q => X.L q θ) (X.phase.proj x θ (e i)))
    (X.phase.proj x θ (e i)) = _
  rw [h1]

omit hx in
/-- The spatial charts are diffeomorphisms of the slice onto `ℝ × ℝ²` with first coordinate `u_ω`,
the metric in the labels is between `K⁻¹I₃` and `K I₃`, and the inverse with fixed labels carries
`∂_t` to `nL`. -/
theorem charts_spec {t : ℝ} (ht : t ∈ Icc 0 S) (θ : Sphere) :
    let a := X.charts.chart θ
    (∃ Φ : Space ≃ₘ[ℝ] (ℝ × Plane), (∀ y, Φ y = (X.phase.u (t,y,θ),a.y t y)) ∧
      ∀ z, Φ.symm z = a.x t z) ∧
    (∀ z w : ℝ × Plane, C.K⁻¹ * (w.1 ^ 2 + ‖w.2‖ ^ 2) ≤
        X.datum.slab.slice (t,a.x t z) (fderiv ℝ (a.x t) z w) (fderiv ℝ (a.x t) z w) ∧
      X.datum.slab.slice (t,a.x t z) (fderiv ℝ (a.x t) z w) (fderiv ℝ (a.x t) z w) ≤
        C.K * (w.1 ^ 2 + ‖w.2‖ ^ 2)) ∧
    ∀ z, HasDerivWithinAt (fun s => (s,a.x s z))
      (X.datum.slab.n (t,a.x t z) • X.L (t,a.x t z) θ) (Icc 0 S) t := by
  intro a
  have hv : ContDiff ℝ ∞ fun q => X.phase.phase θ (t,q) :=
    (slice_smooth X.phase (mem_univ θ) ht).contDiff
  refine ⟨⟨(a.diffeo hv ht).symm,fun _ => rfl,fun _ => rfl⟩,a.label t ht,fun z => ?_⟩
  have h1 : HasDerivWithinAt (fun s => a.x s z)
      (X.datum.slab.n (t,a.x t z) • X.N (t,a.x t z) θ) (Icc 0 S) t :=
    (a.ray z t ht).congr_deriv (congrArg _ (X.transport.direction_eq (p := (t,a.x t z)) ht θ))
  refine ((hasDerivWithinAt_id t _).prodMk h1).congr_deriv ?_
  have hn : X.datum.slab.n (t,a.x t z) ≠ 0 := (X.datum.slab.positive t ht _).ne'
  rw [(X.optical (x := (t,a.x t z)) ht θ).2.2.2.2.1,Prod.smul_mk,smul_eq_mul,mul_inv_cancel₀ hn]

end Curvature.Aggregation.SignedPrefix
