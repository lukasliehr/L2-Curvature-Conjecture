import Curvature.Optical.AngularGeometry.SliceConnection
import Curvature.Optical.AngularGeometry.Cuts

/-!
# The Levi-Civita connection of a cut, also in a time cap

`st:fm114-1:metric-projection`, last sentence. The cut lies in one slice of the slab and has no
boundary. The slice may be a time cap, where the spacetime derivative is one-sided in time. The
spatial part of the spacetime derivative along the cut is the restricted slice connection, so its
projection to the tangent space of the cut is the Levi-Civita connection of the induced metric.
-/

open Set Manifold IsManifold Filter Module Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Atlas (coefficients)
open Chart (Form Lin christoffel)
open Slab (side)
open ClosedData (coords)
open InducedConnection (projection_normal induced_metric)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (D : NormalSlab J E M) {t : ℝ}
    {X H Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace H]
    {I : ModelWithCorners ℝ X H} [TopologicalSpace Q] [ChartedSpace H Q] {ι : Q → M} {q : Q}

/-- The spatial part of the spacetime derivative along a spatial family is the restricted slice
connection. Only the values of the field on the family are used. -/
theorem slice_along (ht : t ∈ J.carrier) (hι : MDifferentiableAt I 𝓘(ℝ,E) ι q)
    {Z : ℝ × M → ℝ × E} {Y : ∀ q : Q, TangentSpace 𝓘(ℝ,E) (ι q)}
    (hZ : DifferentiableWithinAt ℝ (rep (chartAt E (ι q)) Z) (side J.carrier E)
      (t,chartAt E (ι q) (ι q)))
    (he : ∀ᶠ q' in 𝓝 q, Z (t,ι q') = (0,Y q')) (u : TangentSpace I q) :
    Along.Smooth I 𝓘(ℝ,E) ι q Y ∧ (D.cov (t,ι q) Z (0,mfderiv I 𝓘(ℝ,E) ι q u)).2 =
      Along.derivative I (D.riemannian t ht).toSmoothMetric Y q u := by
  let χ := chartAt E (ι q)
  let L : TangentSpace 𝓘(ℝ,E) (ι q) →L[ℝ] E := chartD 𝓘(ℝ,E) (ι q) (ι q)
  have hL (v : E) : L v = v := congrArg Prod.snd (frame_preferred ((t,ι q) : ℝ × M) (0,v))
  let c : Q → ℝ × E := fun q' => (t,χ (ι q'))
  have hχ := mdifferentiableAt_extChartAt (I := 𝓘(ℝ,E)) (mem_chart_source E (ι q))
  have hc₀ : HasMFDerivAt I 𝓘(ℝ,E) (fun q' => χ (ι q')) q (L.comp (mfderiv I 𝓘(ℝ,E) ι q)) :=
    HasMFDerivAt.comp q hχ.hasMFDerivAt hι.hasMFDerivAt
  have hc := mvfderiv_comp₂ (mdifferentiableAt_const (c := t)) hc₀.mdifferentiableAt
    (hasFDerivAt_id (𝕜 := ℝ) ((t,χ (ι q)) : ℝ × E))
  have hm : MapsTo c univ (side J.carrier E) := fun x _ => ⟨ht,mem_univ _⟩
  have hd : HasMFDerivWithinAt I 𝓘(ℝ,ℝ × E) (rep χ Z ∘ c) univ q
      ((fderivWithin ℝ (rep χ Z) (side J.carrier E) (t,χ (ι q))).comp (mvfderiv I c q)) :=
    HasMFDerivWithinAt.comp q hZ.hasFDerivWithinAt.hasMFDerivWithinAt
      hc.1.hasMFDerivAt.hasMFDerivWithinAt hm
  rw [hasMFDerivWithinAt_univ] at hd
  have hz : rep χ Z ∘ c =ᶠ[𝓝 q] fun q' => (0,Along.entry 𝓘(ℝ,E) ι q Y q') := by
    filter_upwards [he,hι.continuousAt.preimage_mem_nhds
      (χ.open_source.mem_nhds (mem_chart_source E (ι q)))] with q' hq hs
    change rep χ Z (coords χ (t,ι q')) = _
    rw [rep_coords hs,hq]
    rfl
  have hy : HasMFDerivAt I 𝓘(ℝ,E) (Along.entry 𝓘(ℝ,E) ι q Y) q
      ((ContinuousLinearMap.snd ℝ ℝ E).comp
        ((fderivWithin ℝ (rep χ Z) (side J.carrier E) (t,χ (ι q))).comp (mvfderiv I c q))) :=
    HasMFDerivAt.comp q (g := (Prod.snd : ℝ × E → E))
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.hasMFDerivAt (hd.congr_of_eventuallyEq hz.symm)
  refine ⟨(Along.smooth_iff hι Y).mpr hy.mdifferentiableAt,?_⟩
  have hv : mvfderiv I c q u = (0,mfderiv I 𝓘(ℝ,E) ι q u) := by
    refine (hc.2 u).trans (Prod.ext ?_ ?_)
    · change mvfderiv I (fun _ : Q => t) q u = 0
      rw [show mvfderiv I (fun _ : Q => t) q = 0 from mfderiv_const]
      rfl
    · exact (DFunLike.congr_fun hc₀.mfderiv u).trans (hL _)
  let y₀ : E := Y q
  have hp : rep χ Z (coords χ (t,ι q)) = (0,y₀) := by
    rw [rep_coords (mem_chart_source E (ι q)),he.self_of_nhds]
    exact frame_preferred (E := E) ((t,ι q) : ℝ × M) ((0,y₀) : ℝ × E)
  apply (chartD_invertible 𝓘(ℝ,E) (mem_extChartAt_source (I := 𝓘(ℝ,E)) (ι q))).injective
  rw [Along.derivative_chart]
  change L _ = mvfderiv I (Along.entry 𝓘(ℝ,E) ι q Y) q u + christoffel
    ((D.riemannian t ht).toSmoothMetric.representative (ι q)) (χ (ι q))
      (L (mfderiv I 𝓘(ℝ,E) ι q u)) (L (Y q))
  rw [hL,hL,hL,representative_christoffel,← D.ΓIn_spatial (chart_mem_maximalAtlas (ι q)) ht
    (χ.map_source (mem_chart_source E (ι q)))]
  have hu : mvfderiv I (Along.entry 𝓘(ℝ,E) ι q Y) q u = (fderivWithin ℝ (rep χ Z)
      (side J.carrier E) (t,χ (ι q)) (0,mfderiv I 𝓘(ℝ,E) ι q u)).2 :=
    (DFunLike.congr_fun hy.mfderiv u).trans (congrArg (fun x => (fderivWithin ℝ (rep χ Z)
      (side J.carrier E) (t,χ (ι q)) x).2) hv)
  rw [hu]
  change (fderivWithin ℝ (rep χ Z) (side J.carrier E) (t,χ (ι q)) (0,mfderiv I 𝓘(ℝ,E) ι q u) +
    D.ΓIn χ (t,χ (ι q)) (0,mfderiv I 𝓘(ℝ,E) ι q u) (rep χ Z (coords χ (t,ι q)))).2 = _
  rw [hp]
  rfl

variable [FiniteDimensional ℝ X] [IsManifold I ∞ Q] [I.Boundaryless]

/-- At every time of the slab, including an included endpoint, the tangential part of the spacetime
derivative along an immersed spatial submanifold without boundary is the Levi-Civita derivative of
the induced metric. -/
theorem cut_connection (ht : t ∈ J.carrier) (hι : ContMDiff I 𝓘(ℝ,E) ∞ ι)
    (hi : ∀ q, Function.Injective (mfderiv I 𝓘(ℝ,E) ι q)) :
    ∃ hg : IsRiemannian I (inducedField I 𝓘(ℝ,E) ι (D.h t)),
      ∀ (q : Q) (Y : ∀ q : Q, TangentSpace I q), MDifferentiableAt I I.tangent (T% Y) q →
        ∀ Z : ℝ × M → ℝ × E, DifferentiableWithinAt ℝ (rep (chartAt E (ι q)) Z)
          (side J.carrier E) (t,chartAt E (ι q) (ι q)) →
          (∀ᶠ q' in 𝓝 q, Z (t,ι q') = (0,mfderiv I 𝓘(ℝ,E) ι q' (Y q'))) →
          ∀ u w : TangentSpace I q,
            D.metric (t,ι q) (D.cov (t,ι q) Z (0,mfderiv I 𝓘(ℝ,E) ι q u))
              (0,mfderiv I 𝓘(ℝ,E) ι q w) = D.metric (t,ι q)
                (0,mfderiv I 𝓘(ℝ,E) ι q (hg.toSmoothMetric.vectorDerivative Y q u))
                  (0,mfderiv I 𝓘(ℝ,E) ι q w) := by
  have hh := D.riemannian t ht
  have hg : IsRiemannian I (inducedField I 𝓘(ℝ,E) ι (D.h t)) :=
    induced_metric hh.toSmoothMetric hι fun q u hu => by
      rw [inducedField_apply]
      exact hh.positive _ _ fun h => hu (hi q (h.trans (map_zero _).symm))
  refine ⟨hg,fun q Y hY Z hZ he u w => ?_⟩
  have h₁ := (D.slice_along ht ((hι q).mdifferentiableAt (by simp)) hZ he u).2
  have h₂ := Along.push_derivative hg.toSmoothMetric hh.toSmoothMetric hι
    ((Along.smooth_iff mdifferentiableAt_id Y).mp hY) u
  have h₃ := InducedConnection.projection_pair hg.toSmoothMetric q (Along.derivative I
    hh.toSmoothMetric (fun q => mfderiv I 𝓘(ℝ,E) ι q (Y q)) q u) w
  rw [h₂.2,inducedField_apply] at h₃
  rw [metric_apply,metric_apply,h₁]
  simp only [mul_zero,zero_add]
  exact h₃.symm

end Curvature.Optical.AngularGeometry.NormalSlab
