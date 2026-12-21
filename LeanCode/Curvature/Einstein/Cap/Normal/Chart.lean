import Curvature.Einstein.Cap.Normal.Polynomial
import Curvature.Einstein.Cap.Normal.Side
import Curvature.Einstein.Cap.Spacelike

/-!
# An open polynomial chart adapted to one boundary

Use the same labels on both sides of the comparison. The first
coordinate of every tangential derivative vanishes, and that of
the transverse derivative is strictly negative. These facts give
both invertibility and the direction of the half-space inverse.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap.Normal

open Sobolev (axis)

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

variable {N M : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M] {ε : ℝ}

variable (A : Face N M ε) (p : N)

def position : Space → X := extChartAt R (A.j p) ∘ A.j ∘ label p

def unitVector (y : Space) : X := chartD R (A.j p) (A.j (label p y)) (A.T (label p y))

def velocity (y : Space) : X := -ε • unitVector A p y

def acceleration (H : X → Chart.Form X) (y : Space) : X :=
  -Chart.christoffel H (position A p y) (velocity A p y) (velocity A p y)

def polynomial (H : X → Chart.Form X) : X → X :=
  poly (position A p) (velocity A p) (acceleration A p H)

theorem polynomial_face (H : X → Chart.Form X) {x : X} (hx : x 0 = 0) :
    polynomial A p H x = position A p (spacePart x) := poly_zero _ _ _ hx

theorem polynomial_center (H : X → Chart.Form X) :
    polynomial A p H 0 = extChartAt R (A.j p) (A.j p) := by
  rw [polynomial_face A p H (x := 0) rfl]
  change extChartAt R (A.j p) (A.j (label p 0)) = _
  rw [label_zero]

structure ChartData where
  Z : OpenPartialHomeomorph X X
  H : X → Chart.Form X
  U : Set X
  rep : MetricRepresentative R A.g (A.j p) (A.j p) H U
  congruent : ∀ y ∈ U, ∃ P : X ≃ₗ[ℝ] X, ∀ u v, H y u v =
    chartMetric R A.g (A.j p) (extChartAt R (A.j p) (A.j p)) (P u) (P v)
  expr : ⇑Z = polynomial A p H
  zero : 0 ∈ Z.source
  smooth : ContDiffOn ℝ ∞ Z Z.source
  inverse : ContDiffOn ℝ ∞ Z.symm Z.target
  side : ∀ x ∈ Z.source, 0 ≤ Z x 0 ↔ x 0 ≤ 0
  strict : ∀ x ∈ Z.source, 0 < Z x 0 ↔ x 0 < 0
  target : ∀ x ∈ Z.source, x 0 ≤ 0 → Z x ∈ (extChartAt R (A.j p)).target
  maps : MapsTo Z Z.source U
  labels : ∀ x ∈ Z.source, spacePart x ∈ D p
  label_source : ∀ x ∈ Z.source, A.j (label p (spacePart x)) ∈ (extChartAt R (A.j p)).source

variable [IsManifold S ∞ N] {A p} {y : Space}

theorem label_diff (hy : y ∈ D p) : MDifferentiableAt S S (label p) y :=
  ((label_smooth p).contMDiffAt ((open_D p).mem_nhds hy)).mdifferentiableAt (by simp)

theorem position_deriv (hy : y ∈ D p)
    (ha : A.j (label p y) ∈ (extChartAt R (A.j p)).source) (u : Space) :
    fderiv ℝ (position A p) y u = chartD R (A.j p) (A.j (label p y))
      (mfderiv S R A.j (label p y) (mfderiv S S (label p) y u)) :=
  A.spacelike.position_deriv (label_diff hy) ha u

theorem unitVector_diff (hy : y ∈ D p)
    (ha : A.j (label p y) ∈ (extChartAt R (A.j p)).source) :
    DifferentiableAt ℝ (unitVector A p) y := by
  have hn := ((A.normal_smooth (A.j p)).contMDiffAt
    (A.smooth.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' ha))).mdifferentiableAt (by simp)
  exact mdifferentiableAt_iff_differentiableAt.mp (hn.comp y (label_diff hy))

omit [IsManifold S ∞ N] in
private theorem velocity_sign (ha : A.j (label p y) ∈ (extChartAt R (A.j p)).source) :
    velocity A p y 0 < 0 := by
  change -ε * unitVector A p y 0 < 0
  rw [neg_mul]
  exact neg_neg_of_pos (A.inward _ _ ha)

private theorem polynomial_injective {H : X → Chart.Form X}
    (hd : DifferentiableAt ℝ (polynomial A p H) 0) :
    Function.Injective (fderiv ℝ (polynomial A p H) 0) := by
  have ha : A.j (label p 0) ∈ (extChartAt R (A.j p)).source := by
    rw [label_zero]
    exact mem_extChartAt_source _
  have hn := (velocity_sign ha).ne
  have he (v : X) : fderiv ℝ (polynomial A p H) 0 v =
      v 0 • velocity A p 0 + chartD R (A.j p) (A.j (label p 0))
        (mfderiv S R A.j (label p 0) (mfderiv S S (label p) 0 (spacePart v))) := by
    unfold polynomial
    rw [poly_deriv hd rfl,show spacePart 0 = 0 by rfl,position_deriv (zero_mem_D p) ha]
  intro u v huv
  rw [he,he] at huv
  have h₀ := congrArg (fun z : X => z 0) huv
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,A.tangent_zero ha,add_zero] at h₀
  have ht := mul_right_cancel₀ hn h₀
  rw [ht,add_right_inj] at huv
  have hw := label_injective p (zero_mem_D p)
    (A.immersion _ ((chartD_invertible R ha).injective huv))
  calc
    u = point (u 0) (spacePart u) := (point_spacePart u).symm
    _ = v := by rw [ht,hw,point_spacePart]

private theorem label_patch (A : Face N M ε) (p : N) {H : X → Chart.Form X} {U : Set X}
    (h : MetricRepresentative R A.g (A.j p) (A.j p) H U) :
    ∃ Y : Set Space, IsOpen Y ∧ 0 ∈ Y ∧ Y ⊆ D p ∧
      (∀ y ∈ Y, A.j (label p y) ∈ (extChartAt R (A.j p)).source) ∧
      ContDiffOn ℝ ∞ (polynomial A p H) (spacePart ⁻¹' Y) := by
  let α := extChartAt R (A.j p)
  let W := D p ∩ (A.j ∘ label p) ⁻¹' α.source
  have hc : ContMDiffOn R 𝓘(ℝ,X) ∞ α α.source := by
    unfold α
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hj := A.smooth.comp_contMDiffOn (label_smooth p)
  have hw : IsOpen W := hj.continuousOn.isOpen_inter_preimage (open_D p)
    (isOpen_extChartAt_source _)
  have hq : ContDiffOn ℝ ∞ (position A p) W := contMDiffOn_iff_contDiffOn.mp
    (hc.comp (hj.mono inter_subset_left) inter_subset_right)
  have ht : ContDiffOn ℝ ∞ (unitVector A p) W := contMDiffOn_iff_contDiffOn.mp
    ((A.normal_smooth (A.j p)).comp ((label_smooth p).mono inter_subset_left) inter_subset_right)
  have hv : ContDiffOn ℝ ∞ (velocity A p) W := ht.const_smul _
  let Y := W ∩ position A p ⁻¹' U
  have hY : IsOpen Y := hq.continuousOn.isOpen_inter_preimage hw h.metric.isOpen
  have h₀ : (0 : Space) ∈ Y := by
    refine ⟨⟨zero_mem_D p,?_⟩,?_⟩
    · simpa only [mem_preimage,Function.comp_apply,label_zero] using h.source
    · simpa only [mem_preimage,position,Function.comp_apply,label_zero] using h.mem
  have hΓ := h.metric.smooth_christoffel.comp (s := Y) (hq.mono inter_subset_left)
    inter_subset_right
  have hv' := hv.mono (show Y ⊆ W from inter_subset_left)
  exact ⟨Y,hY,h₀,fun _ hy => hy.1.1,fun _ hy => hy.1.2,
    poly_smooth (hq.mono inter_subset_left) hv' ((hΓ.clm_apply hv').clm_apply hv').neg⟩

theorem chart_exists (A : Face N M ε) (p : N) : Nonempty (ChartData A p) := by
  have ha := mem_extChartAt_source (I := R) (A.j p)
  obtain ⟨U,H,h,hc⟩ := exists_metricRepresentative R ha A.metric.symm
    (A.metric.nondegenerate _) (A.metric.entries _ _ ha)
  obtain ⟨Y,hY,h₀,hD,hα,hs⟩ := label_patch A p h
  let α := extChartAt R (A.j p)
  have hh : ∀ᶠ z in 𝓝[range R] α (A.j p), z ∈ α.target :=
    extChartAt_target_mem_nhdsWithin _
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hh)
  let f := polynomial A p H
  let W := spacePart ⁻¹' Y ∩ f ⁻¹' (U ∩ V)
  have hw : IsOpen W := hs.continuousOn.isOpen_inter_preimage
    (hY.preimage CanonicalData.spatialOut.continuous) (h.metric.isOpen.inter ho)
  have h₀' : (0 : X) ∈ W := by
    refine ⟨h₀,?_⟩
    rw [mem_preimage,show f 0 = α (A.j p) from polynomial_center A p H]
    exact ⟨h.mem,hv⟩
  have hf : ContDiffOn ℝ ∞ f W := hs.mono inter_subset_left
  have hd := (hf.contDiffAt (hw.mem_nhds h₀')).differentiableAt (by simp)
  have hn : fderiv ℝ f 0 (axis 0) 0 < 0 := by
    unfold f polynomial
    rw [poly_normal hd rfl]
    exact velocity_sign (hα _ h₀)
  have hb (x : X) (hx : x ∈ W) (ht : x 0 = 0) : f x 0 = 0 := by
    rw [show f x = position A p (spacePart x) from polynomial_face A p H ht]
    exact A.first_zero _ (hα _ hx.1)
  obtain ⟨Z,hZ,hz,hw',hs',hi,hl,hr⟩ := reversed_inverse hw h₀' hf hb
    (polynomial_injective hd) hn
  refine ⟨Z,H,U,h,hc,hZ,hz,hs',hi,hl,hr,?_,?_,fun _ hx => hD (hw' hx).1,
    fun _ hx => hα _ (hw' hx).1⟩
  · intro x hx ht
    apply hV (show Z x ∈ V by rw [hZ]; exact (hw' hx).2.2)
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (hl x hx).mpr ht
  · intro x hx
    rw [hZ]
    exact (hw' hx).2.1

end Curvature.Einstein.Cap.Normal
