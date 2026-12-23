import Curvature.Aggregation.SignedPrefix.Face
import Curvature.FIO.Face.Source
import Curvature.Optical.HessianProjection.SlabGerms

/-!
# The optical faces of a signed prefix

For `st:p1-source:derivative`, step 1. The slab, the increasing phase and the transported charts of
a signed prefix with face data are the data of `st:fd140-1:face` with the constant `K_f`. The mixed
norms and the face norms agree. The coordinate bounds of item (4) give the hypotheses of
`st:fd140-1:cutoff-coefficients`.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.FIO.Face

open Aggregation
open Angular (Space Sphere planeAt)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab ordinaryLength)
open Optical.PhaseSlab (cartesianLength)
open Sobolev (axis)
open Strategy.Provisional (planeCoordinates)
open TransportCap (Plane RayChart SliceChart mixed mixed_top)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
    {Kf Raff : ℝ} (h : X.FaceInput Kf Raff)

/-- The slab and the phase of a signed prefix with the comparison constant of the face data. -/
def prefixSlab : BufferSlab S Kf where
  toOpticalSlab := X.opticalSlab
  S_le := X.datum.le_one
  one_le_Λ := h.one_le
  vacuum := X.datum.vacuum
  maximal := X.datum.maximal
  lapse := X.lapse
  lower t ht x v := (h.compared (t,x) ht v).1
  upper t ht x v := (h.compared (t,x) ht v).2

private theorem coordinates_smooth {θ : Sphere} (a : NormalizedPhase.AngularBasis θ) :
    ContDiff ℝ ∞ (planeCoordinates a) := by
  refine contDiff_euclidean.mpr fun i => ?_
  change ContDiff ℝ ∞ fun x : Space => ⟪(a i : Space),x⟫_ℝ
  exact contDiff_const.inner ℝ contDiff_id

private theorem vector_smooth {θ : Sphere} (a : NormalizedPhase.AngularBasis θ) :
    ContDiff ℝ ∞ (planeVector a) := by
  change ContDiff ℝ ∞ fun y : Plane => ∑ i, y i • (a i : Space)
  refine ContDiff.sum fun i _ => ?_
  have hy : ContDiff ℝ ∞ fun y : Plane => y i := contDiff_euclidean.mp contDiff_id i
  exact hy.smul contDiff_const

/-- The transported chart of a face of the prefix. -/
def prefixFace (θ : Sphere) : OpticalFace (prefixSlab h) θ where
  x w := (X.charts.chart θ).x w.1 w.2
  labels q := (X.phase.phase θ q,(X.charts.chart θ).y q.1 q.2)
  smooth := fun w hw => by
    have h₀ := X.charts.smooth_inverse.fixed (mem_univ θ)
    have h₁ := (h₀ (w.1,(w.2.1,planeVector (X.charts.basis θ) w.2.2)) ⟨hw.1,mem_univ _⟩).precomp
      (a := fun w : ℝ × (ℝ × Plane) => (w.1,(w.2.1,planeVector (X.charts.basis θ) w.2.2)))
      (p := w) isOpen_univ (mem_univ _) (contDiff_fst.prodMk ((contDiff_fst.comp
        contDiff_snd).prodMk ((vector_smooth _).comp (contDiff_snd.comp contDiff_snd)))).contDiffOn
      fun q hq => ⟨hq.1,mem_univ _⟩
    refine h₁.congr (.of_forall fun q => ?_)
    change (X.charts.chart θ).x q.1 (q.2.1,planeCoordinates (X.charts.basis θ)
      (planeVector (X.charts.basis θ) q.2.2)) = _
    rw [planeCoordinates_vector]
  labels_smooth := fun q hq => by
    have h₀ := (X.charts.smooth.fixed (mem_univ θ) q hq).postcomp hq isOpen_univ (mem_univ _)
      (coordinates_smooth (X.charts.basis θ)).contDiffOn
    have h₁ := Canonical.phase_smooth X.phase θ q hq
    refine (Exterior.ScaledPhase.germ_pair h₁ h₀).congr (.of_forall fun q => ?_)
    change (_,planeCoordinates (X.charts.basis θ) (planeVector (X.charts.basis θ) _)) = _
    rw [planeCoordinates_vector]
  left t ht w := Prod.ext ((X.charts.chart θ).level t ht w) ((X.charts.chart θ).right t ht w)
  right t ht y := (X.charts.chart θ).left t ht y
  level t ht w := (X.charts.chart θ).level t ht w
  velocity t ht w := (X.charts_spec ht θ).2.2 w
  comparable t ht w v := h.label θ t ht w v

/-! ### The norms -/

/-- The face norm of the prefix is the norm of `L²(H_z,dt dA_t)`. -/
theorem prefix_norm (θ : Sphere) (v : ℝ) (F : ℝ × Space → ℝ) :
    norm (prefixSlab h) θ v 2 F = X.faceNorm v θ F := rfl

/-- The norms of `L²_y L^∞_t` in the transported labels agree. -/
theorem prefix_normS (θ : Sphere) (v : ℝ) (F : ℝ × Space → ℝ) :
    (prefixFace h θ).normS v F = (X.charts.chart θ).faceR v F := by
  rw [SliceChart.faceR,mixed_top,OpticalFace.normS,ChartNorm.eval,power_two]
  rfl

/-- The norms of `L^∞_y L²_t` in the transported labels agree. -/
theorem prefix_normQ (θ : Sphere) (v : ℝ) (F : ℝ × Space → ℝ) :
    (prefixFace h θ).normQ v F = (X.charts.chart θ).faceQ v F := by
  rw [SliceChart.faceQ,mixed,eLpNorm_exponent_top,eLpNormEssSup,OpticalFace.normQ,ChartNorm.eval]
  refine congrArg (fun f => essSup f volume) (funext fun y => ?_)
  rw [timeSquare_eq,enorm_eq_self]
  exact eLpNorm_enorm _

/-! ### The bounds of the cutoff -/

/-- The two lengths of the first coordinate derivatives of the metric agree. -/
theorem prefix_slope (q : ℝ × Space) :
    slopeLength (fun y => (prefixSlab h).slab.slice (q.1,y)) q.2 = metricSlope X.datum.slab q := rfl

/-- The two lengths of `∇N` agree. -/
theorem prefix_gradN (θ : Sphere) {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
    ordinaryLength (prefixSlab h).phase θ .gradN q = X.normalSlope q θ := by
  refine congrArg (fun F => PhaseSlab.size X.datum.slab q (two F))
    (ContinuousLinearMap.ext fun Y => ContinuousLinearMap.ext fun Z => ?_)
  change PhaseSlab.observer X.datum.slab q ((0:ℝ),
    PhaseSlab.covE X.datum.slab q (fun q => X.N q θ) ((0:ℝ),Y.2)) Z =
      X.datum.slab.slice q (PhaseSlab.covE X.datum.slab q (fun q => X.N q θ) ((0:ℝ),Y.2)) Z.2
  rw [PhaseSlab.observer_split X.datum.slab hq]
  ring

private theorem entry_le {r : ℕ} (F : Space [×r]→L[ℝ] ℝ) (a : Fin r → Fin 3) :
    |F fun i => axis (a i)| ≤ cartesianLength F := by
  have h := PiLp.norm_apply_le (Optical.AngularGeometry.array
    (fun i : Fin 3 => (EuclideanSpace.single i 1 : Space)) F) a
  exact h

/-- The coordinate `C²` norm bounds the function and its Cartesian derivatives of order at most
two. -/
theorem coordinate_bounds {f : Space → ℝ} {b : ℝ} (hf : ContDiff ℝ ∞ f) (hb : 0 ≤ b)
    (h : coordinateC2 f ≤ ENNReal.ofReal b) : (∀ x, |f x| ≤ b) ∧
      (∀ x i, |fderiv ℝ f x (axis i)| ≤ b) ∧
      ∀ x i j, |fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)| ≤ b := by
  have hj (j : ℕ) (hj : j ∈ Finset.range 3) (x : Space) :
      cartesianLength (iteratedFDeriv ℝ j f x) ≤ b := by
    refine (ENNReal.ofReal_le_ofReal_iff hb).mp (le_trans ?_ h)
    exact (le_iSup (fun x => ENNReal.ofReal (cartesianLength (iteratedFDeriv ℝ j f x))) x).trans
      (Finset.single_le_sum (f := fun j => ⨆ x, ENNReal.ofReal
        (cartesianLength (iteratedFDeriv ℝ j f x))) (fun _ _ => zero_le) hj)
  refine ⟨fun x => ?_,fun x i => ?_,fun x i j => ?_⟩
  · have h₀ := (entry_le _ Fin.elim0).trans (hj 0 (by simp) x)
    rwa [iteratedFDeriv_zero_apply] at h₀
  · have h₁ := (entry_le _ ![i]).trans (hj 1 (by simp) x)
    rwa [iteratedFDeriv_one_apply] at h₁
  · have h₂ := (entry_le _ ![i,j]).trans (hj 2 (by simp) x)
    rw [iteratedFDeriv_two_apply] at h₂
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
    have he : fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i) =
        fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [he]
    exact h₂

/-- The derivative of the output cutoff vanishes outside the region of item (4). -/
theorem cutoff_region (C : PrefixChoices p) {x : Space} (hx : fderiv ℝ C.χ₀ x ≠ 0) :
    C.R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * C.R := by
  refine ⟨not_lt.mp fun hn => hx ?_,?_⟩
  · have he : C.χ₀ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hn] with y hy
      exact C.one y (le_of_lt hy)
    rw [he.fderiv_eq,fderiv_fun_const]
    rfl
  · exact mem_closedBall_zero_iff.mp (C.tsupport_subset (support_fderiv_subset ℝ hx))

/-- The two coefficients `C₀ = χ₀` and `C₁ = LC₀` and their slice gradients are bounded on the ball
of the cutoff and vanish outside it. The constant is fixed by `K_f`. -/
theorem prefix_cutoff (hK : 1 ≤ Kf) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (C : PrefixChoices p) {S η : ℝ}
    {X : SignedPrefix C S η} {Raff : ℝ} (h : X.FaceInput Kf Raff) (θ : Sphere) (q : ℝ × Space),
    q.1 ∈ Icc 0 S →
      |cutoff₀ C.χ₀ q| + X.datum.slab.length q (X.datum.slab.grad q (cutoff₀ C.χ₀)) ≤
        c₀ * (Icc 0 S ×ˢ closedBall (0:Space) (2 * C.R)).indicator 1 q ∧
      |cutoff₁ (prefixSlab h) θ C.χ₀ q| +
          X.datum.slab.length q (X.datum.slab.grad q (cutoff₁ (prefixSlab h) θ C.χ₀)) ≤
        c₀ * (Icc 0 S ×ˢ closedBall (0:Space) (2 * C.R)).indicator 1 q := by
  obtain ⟨c₀,hc,hb⟩ := cutoff_coefficients hK
  refine ⟨c₀,hc,fun C {S η X Raff} h θ q hq => ?_⟩
  obtain ⟨b₀,b₁,b₂⟩ := coordinate_bounds C.smooth (zero_le_one.trans hK) h.cutoff
  refine (hb (prefixSlab h) θ C.smooth C.tsupport_subset b₀ b₁ b₂ (fun r hr hx => ?_) q hq).2
  obtain ⟨h₁,h₂⟩ := cutoff_region C hx
  rw [prefix_gradN h θ hr]
  exact h.region r.1 hr r.2 h₁ h₂ θ

end Curvature.FIO.Face
