import Curvature.Optical.PhaseSlab.Calculus.Wave
import Curvature.Optical.PhaseSlab.Norms

/-!
# The slab calculus on a normal product

The metric `-n²dt² + h(t)` of a `NormalSlab` is a smooth Lorentzian metric in the sense of
`st:fm064-1:slab-calculus`. Its Christoffel coefficients are those of the normal slab, and `box`
is the wave operator on real and complex functions, the same in all charts and bases.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.SlabCalculus

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord change)

variable {J : Time.Domain} {E M F F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (D : NormalSlab J E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M} {z : ℝ × E}

local notation "𝓢" => 𝓘(ℝ,E)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem formIn_normal (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z ∈ region J χ) :
    formIn D.metric χ z = D.metricIn χ z := by
  refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
  let p : ℝ × M := (z.1,χ.symm z.2)
  have hx : p.2 ∈ χ.source := χ.map_target hz.2
  have hc : coords χ p = z := Prod.ext rfl (χ.right_inv hz.2)
  have h := D.metricIn_frame hχ hx ((chartFrame hχ hx).symm X) ((chartFrame hχ hx).symm Y)
  have hf (X : ℝ × E) : frame χ p ((chartFrame hχ hx).symm X) = X :=
    (chartFrame hχ hx).apply_symm_apply X
  rw [hc,hf,hf] at h
  rw [h]
  have hy : χ (χ.symm z.2) = z.2 := χ.right_inv hz.2
  change D.metric p ((ContinuousLinearMap.id ℝ ℝ).prodMap
    (mfderiv 𝓢 𝓢 χ.symm z.2 : E →L[ℝ] E) X) ((ContinuousLinearMap.id ℝ ℝ).prodMap
    (mfderiv 𝓢 𝓢 χ.symm z.2 : E →L[ℝ] E) Y) = _
  conv_lhs => rw [← hy]
  rfl

/-- A normal product as a smooth Lorentzian metric on the slab. -/
def ofNormal : SlabMetric J E M where
  form := D.metric
  symm := fun p hp X Y => by
    rw [D.metric_apply,D.metric_apply,(D.riemannian _ hp).symm]
    ring
  lorentz := fun p hp => by
    obtain ⟨c,hc⟩ := PhaseSlab.exists_slice_frame D hp
    obtain ⟨b,h0,hs,-⟩ := PhaseSlab.adapted_frame D hp hc
    have hn := (D.positive p.1 hp p.2).ne'
    have hT (v : E) : D.metric p (D.T p) ((0:ℝ),v) = 0 := by
      rw [D.metric_apply]
      change -(D.n p)^2 * (D.n p)⁻¹ * 0 + D.slice p 0 v = 0
      rw [map_zero,zero_apply]
      ring
    refine ⟨b,fun i j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rw [if_pos rfl,if_pos rfl,h0]
      change D.metric p (D.T p) (D.T p) = -1
      rw [D.metric_apply]
      change -(D.n p)^2 * (D.n p)⁻¹ * (D.n p)⁻¹ + D.slice p 0 0 = -1
      rw [map_zero,add_zero]
      field_simp
    · rw [if_neg (Fin.succ_ne_zero j).symm,h0,hs]
      exact hT (c j)
    · rw [if_neg (Fin.succ_ne_zero i),h0,hs]
      change D.metric p ((0:ℝ),c i) (D.T p) = 0
      rw [D.metric_apply]
      change -(D.n p)^2 * 0 * (D.n p)⁻¹ + D.slice p (c i) 0 = 0
      rw [map_zero]
      ring
    · rw [hs,hs]
      change D.metric p ((0:ℝ),c i) ((0:ℝ),c j) = _
      rw [D.metric_apply]
      simp only [mul_zero,zero_add,Fin.succ_ne_zero,if_false,Fin.succ_inj]
      exact hc i j
  smooth := fun χ hχ m => by
    refine (ContDiffOn.congr (f := D.metricIn χ) ?_ fun z hz => formIn_normal D hχ hz)
    refine ((D.chart hχ (isOpen_univ (X := ℝ))).smooth_g.of_le (by exact_mod_cast le_top)).mono ?_
    exact fun z hz => mem_patchK.mpr hz

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The Christoffel coefficients of the normal slab. -/
theorem ofNormal_connection (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z ∈ region J χ) :
    (ofNormal D).connection χ z = D.ΓIn χ z := by
  have he : (ofNormal D).inChart χ =ᶠ[𝓝[side J.carrier E] z] D.metricIn χ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((isOpen_univ.prod χ.open_target).mem_nhds ⟨mem_univ _,hz.2⟩)] with w hw hw'
    exact formIn_normal D hχ ⟨hw.1,hw'.2⟩
  have hv := he.eq_of_nhdsWithin ⟨hz.1,mem_univ _⟩
  rw [SlabMetric.connection,ΓIn,he.fderivWithin_eq hv,hv]

/-- The scalar wave operator of a normal product. -/
def box (v : ℝ × M → F) (p : ℝ × M) : F :=
  (ofNormal D).wave (finBasisOfFinrankEq ℝ E D.dimension) v p

/-- The coordinate formula for the wave operator, in every chart and basis. -/
theorem box_chart {v : ℝ × M → F} (hv : Regular E J 2 v) (u : Basis (Fin 3) ℝ E)
    (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) :
    box D v p = (ofNormal D).waveIn u χ v (coords χ p) :=
  ((ofNormal D).wave_basis _ u v hp).trans ((ofNormal D).wave_chart u hχ hv hp hx)

theorem box_linear {v : ℝ × M → F} (hv : Regular E J 2 v) (P : F →L[ℝ] F')
    (hp : p.1 ∈ J.carrier) : box D (fun q => P (v q)) p = P (box D v p) :=
  (ofNormal D).wave_linear _ P hv hp

theorem box_regular {v : ℝ × M → F} {m : ℕ} (hv : Regular E J (m+2) v) :
    Regular E J m (box D v) := (ofNormal D).wave_regular _ hv

end Curvature.Optical.SlabCalculus
