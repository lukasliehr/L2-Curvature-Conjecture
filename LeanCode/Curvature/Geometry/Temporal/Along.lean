import Curvature.Geometry.Temporal.Along.Curve
import Curvature.Geometry.Temporal.Regularity.Frame

/-!
# Coordinate independence along a normal parametrization

For `st:fd010-1:normal-data` and Step 4 of `st:fd010-1:normal-regularity`,
restrict to the time curve or to a coordinate line. The connection is
intrinsic already under the pointwise differentiability assumptions.
No time derivative of the lapse is used.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)
open Chart

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ,X)

namespace Parametrization

variable (P : Parametrization I g J t F)

include P in
theorem curve_continuous (x : N) : ContinuousOn (fun s => F (s,x)) J.carrier :=
  continuousOn_iff_continuous_restrict.mpr
    (P.embedding.continuous.comp (continuous_id.prodMk continuous_const))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] (h : Space I g J t)
    (Y : ∀ z, TangentSpace I (F z)) {s : ℝ} {x : N}
    {a : M} {G : E → Form E} {U : Set E} {v : E}

/-- Covariant time derivative in the direction of increasing real time. -/
def timeD (_P : Parametrization I g J t F) (h : Space I g J t)
    (Y : ∀ z, TangentSpace I (F z)) (s : ℝ) (x : N) : TangentSpace I (F (s,x)) :=
  alongD h.slab.metric.toSmoothMetric (fun r => F (r,x)) (fun r => Y (r,x)) J.carrier s

theorem timeD_chart (hs : s ∈ J.carrier) (hG : MetricRepresentative I g a (F (s,x)) G U)
    (hY : HasDerivWithinAt (fun r => chartD I a (F (r,x)) (Y (r,x))) v J.carrier s) :
    chartD I a (F (s,x)) (P.timeD h Y s x) =
      v + christoffel G (extChartAt I a (F (s,x)))
        (chartD I a (F (s,x)) (normalVelocity I g t (F (s,x))))
        (chartD I a (F (s,x)) (Y (s,x))) :=
  alongD_chart (γ := fun r => F (r,x)) (Y := fun r => Y (r,x))
    h.slab.metric.toSmoothMetric h.atlas hG hs (J.uniqueDiff _ hs)
    (P.curve_continuous x _ hs) (P.velocity _ hs _ _ hG.source) hY

/-- Spatial directional derivative for a section for which just this
one coordinate direction is known. The tangent at 0 is the tangent
at the original point because the line starts there. -/
def lineD (_P : Parametrization I g J t F) (h : Space I g J t)
    (Y : ∀ z, TangentSpace I (F z)) (χ : OpenPartialHomeomorph N X)
    (s : ℝ) (y u : X) :=
  alongD h.slab.metric.toSmoothMetric
    (fun r : ℝ => F (s,χ.symm (y + r • u)))
    (fun r => Y (s,χ.symm (y + r • u))) univ 0

theorem lineD_chart {χ : OpenPartialHomeomorph N X} (hχ : χ ∈ maximalAtlas S ∞ N)
    (hs : s ∈ J.carrier) {y : X} (hy : y ∈ χ.target)
    (hG : MetricRepresentative I g a (F (s,χ.symm y)) G U) (u : X)
    (hY : HasLineDerivAt ℝ (fun w => chartD I a (F (s,χ.symm w)) (Y (s,χ.symm w))) v y u) :
    chartD I a (F (s,χ.symm (y + (0:ℝ) • u))) (P.lineD h Y χ s y u) =
      v + christoffel G (extChartAt I a (F (s,χ.symm y)))
        (labelD I F χ a (s,y) u) (chartD I a (F (s,χ.symm y)) (Y (s,χ.symm y))) := by
  let f := ambient F s ∘ χ.symm
  have hf := ((P.smooth s hs).mdifferentiable (by simp) _).comp y
    ((contMDiffAt_symm_of_mem_maximalAtlas hχ hy).mdifferentiableAt (by simp))
  have he : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) (f y) :=
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source I]; exact hG.source)
  have hd : HasDerivAt (fun r : ℝ => extChartAt I a (f (y + r • u)))
      (labelD I F χ a (s,y) u) 0 :=
    (mdifferentiableAt_iff_differentiableAt.mp (he.comp y hf)).hasFDerivAt.hasLineDerivAt u
  have hc : ContinuousAt (fun r : ℝ => f (y + r • u)) 0 := by
    have hh : ContinuousAt f (y + (0:ℝ) • u) := by simpa [f] using hf.continuousAt
    exact hh.comp (f := fun r : ℝ => y + r • u) (by fun_prop)
  have hg : MetricRepresentative I g a (f (y + (0:ℝ) • u)) G U := by simpa [f,ambient] using hG
  have hY' : HasDerivAt (fun r : ℝ =>
      chartD I a (f (y + r • u)) (Y (s,χ.symm (y + r • u)))) v 0 := hY
  have H := alongD_chart (γ := fun r : ℝ => f (y + r • u))
    (Y := fun r => Y (s,χ.symm (y + r • u))) h.slab.metric.toSmoothMetric h.atlas hg
    (mem_univ _) (uniqueDiffOn_univ _ (mem_univ _)) hc.continuousWithinAt
    hd.hasDerivWithinAt hY'.hasDerivWithinAt
  refine H.trans ?_
  have h₀ : y + (0:ℝ) • u = y := by simp
  have he := congrArg (fun w => chartD I a (f w) (Y (s,χ.symm w))) h₀
  dsimp only [alongCoords]
  rw [he,h₀]
  rfl

/-- Use the identity at parameter zero to place the result of line
differentiation in the actual tangent space over the starting point. -/
def spatialD (χ : OpenPartialHomeomorph N X) (s : ℝ) (y u : X) :
    TangentSpace I (F (s,χ.symm y)) :=
  Eq.rec (motive := fun w _ => TangentSpace I (F (s,χ.symm w)))
    (P.lineD h Y χ s y u) (show y + (0:ℝ) • u = y by simp)

theorem spatialD_chart {χ : OpenPartialHomeomorph N X} (hχ : χ ∈ maximalAtlas S ∞ N)
    (hs : s ∈ J.carrier) {y : X} (hy : y ∈ χ.target)
    (hG : MetricRepresentative I g a (F (s,χ.symm y)) G U) (u : X)
    (hY : HasLineDerivAt ℝ (fun w => chartD I a (F (s,χ.symm w)) (Y (s,χ.symm w))) v y u) :
    chartD I a (F (s,χ.symm y)) (P.spatialD h Y χ s y u) =
      v + christoffel G (extChartAt I a (F (s,χ.symm y)))
        (labelD I F χ a (s,y) u) (chartD I a (F (s,χ.symm y)) (Y (s,χ.symm y))) := by
  have he (w : X) (hw : w = y) (W : TangentSpace I (F (s,χ.symm w))) :
      chartD I a (F (s,χ.symm y))
        (Eq.rec (motive := fun w _ => TangentSpace I (F (s,χ.symm w))) W hw) =
        chartD I a (F (s,χ.symm w)) W := by subst w; rfl
  exact (he _ (by simp : y + (0:ℝ) • u = y) _).trans (P.lineD_chart h Y hχ hs hy hG u hY)

/-- When the full spatial differential exists, restricting to a line
gives precisely the connection along the fixed-time immersion. -/
theorem spatialD_eq_derivativeAlong {χ : OpenPartialHomeomorph N X}
    (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier) {y : X} (hy : y ∈ χ.target) (u : X)
    (hY : MDifferentiableAt S 𝓘(ℝ,E)
      (fun x => chartD I (F (s,χ.symm y)) (F (s,x)) (Y (s,x))) (χ.symm y)) :
    P.spatialD h Y χ s y u =
      Hypersurface.derivativeAlong S I h.slab.metric.toSmoothMetric (ambient F s)
        (fun x => Y (s,x)) (χ.symm y) (mfderiv S S χ.symm y u) := by
  let p := F (s,χ.symm y)
  let Z := fun x => chartD I p (F (s,x)) (Y (s,x))
  let B := Z ∘ χ.symm
  have hc := (contMDiffAt_symm_of_mem_maximalAtlas hχ hy).mdifferentiableAt (by simp)
  have he : fderiv ℝ B y u = mfderiv S 𝓘(ℝ,E) Z (χ.symm y) (mfderiv S S χ.symm y u) := by
    rw [← mfderiv_eq_fderiv,mfderiv_comp _ hY hc]
    rfl
  have hd := (mdifferentiableAt_iff_differentiableAt.mp (hY.comp y hc)).hasFDerivAt.hasLineDerivAt u
  obtain ⟨_,hG⟩ := h.slab.metric.toSmoothMetric.representative_spec p
  apply (chartD_invertible I hG.source).injective
  have hh := P.spatialD_chart h Y hχ hs hy hG u hd
  refine hh.trans ?_
  have hz : (s,y) ∈ region I J F χ p := ⟨⟨hs,hy⟩,hG.source⟩
  have hl := P.label_deriv hχ hz u
  change fderiv ℝ B y u + christoffel _ _ (labelD I F χ p (s,y) u) _ = _
  rw [he,labelD,hl]
  exact ((chartD_invertible I hG.source).self_apply_inverse _).symm

end Parametrization
end Curvature.Temporal
