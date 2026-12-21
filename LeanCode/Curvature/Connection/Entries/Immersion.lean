import Curvature.Connection.Entries.Chart
import Curvature.Connection.Setting.Level

/-!
# The derivative along the level in extended charts

For `st:connection:entries` (b)–(c). Express the derivative of the
tangent inclusion on arbitrary leaf fields using just the germ of their
smooth representative. Subtract the intrinsic derivative to isolate
the symmetric second derivative of the inclusion.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

open Chart
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)
variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

namespace Level

variable {p : N} {f : X → E} {W : Set X} {U : Set X} {V D : Set E}
    {h : X → Form X} {G : E → Form E} {T : E → E}

include C L in
theorem immersion_at
    (R : ChartRepresentative J I j p (j p) p f W)
    (A : MetricRepresentative J (inducedField J I j g) p p h U)
    (B : MetricRepresentative I g (j p) (j p) G V)
    (F : VectorRepresentative I (normal I g t) (j p) (j p) T D) :
    ∃ S, Immersion.At f h G T U S V (extChartAt J p p) := by
  let L' := U ∩ (W ∩ f ⁻¹' (V ∩ D))
  have ho : IsOpen L' := A.metric.isOpen.inter
    (R.smooth.continuousOn.isOpen_inter_preimage R.isOpen (B.metric.isOpen.inter F.isOpen))
  have hm : extChartAt J p p ∈ (extChartAt J p).target ∩ L' := by
    refine ⟨mem_extChartAt_target _,A.mem,R.mem,?_⟩
    rw [mem_preimage, R.agrees p A.source R.mem]
    exact ⟨B.mem,F.mem⟩
  have hx := R.agrees p A.source R.mem
  refine ⟨_,A.metric,B.metric,A.mem,hx.symm ▸ B.mem,hm,
    ((uniqueDiffOn_extChartAt_target p).inter ho) _ hm,
    R.smooth.contDiffAt (R.isOpen.mem_nhds R.mem),?_,?_,?_⟩
  · rw [hx]
    exact (F.smooth.contDiffAt (F.isOpen.mem_nhds F.mem)).differentiableAt (by simp)
  · intro y hy u v
    obtain ⟨q,hq,rfl⟩ := (extChartAt J p).surjOn hy.1
    have hw := hy.2.2.1
    have hq' := R.mapsTo q hq hw
    have hv : f (extChartAt J p q) ∈ V := hy.2.2.2.1
    rw [R.agrees _ hq hw] at hv
    obtain ⟨u,rfl⟩ := (chartD_invertible J hq).surjective u
    obtain ⟨v,rfl⟩ := (chartD_invertible J hq).surjective v
    have hj := L.smooth.mdifferentiable (by simp) q
    rw [R.deriv hq hw hj, R.deriv hq hw hj, R.agrees _ hq hw,
      B.eval hq' hv, A.eval hq hy.2.1, inducedField_apply]
  · intro y hy u
    obtain ⟨q,hq,rfl⟩ := (extChartAt J p).surjOn hy.1
    have hw := hy.2.2.1
    have hq' := R.mapsTo q hq hw
    have hv : f (extChartAt J p q) ∈ V ∩ D := hy.2.2.2
    rw [R.agrees _ hq hw] at hv
    obtain ⟨u,rfl⟩ := (chartD_invertible J hq).surjective u
    rw [R.deriv hq hw (L.smooth.mdifferentiable (by simp) q), R.agrees _ hq hw,
      F.eval hq' hv.2, B.eval hq' hv.1]
    exact L.orthogonal C.metric.toSmoothMetric C.clock _ _

def tangentDerivative (J : ModelWithCorners ℝ X K) (hg : SmoothMetric I g)
    (j : N → M) (Y : ∀ q : N, TangentSpace J q) (p : N) (u : TangentSpace J p) :=
  Hypersurface.derivativeAlong J I hg j (fun q => mfderiv J I j q (Y q)) p u

variable {Y : ∀ q : N, TangentSpace J q} {Z : X → X} {W' : Set X}

include L in
theorem derivative_coords (hg : SmoothMetric I g) (R : ChartRepresentative J I j p (j p) p f W)
    (B : VectorRepresentative J Y p p Z W') (u : TangentSpace J p) :
    chartD I (j p) (j p) (tangentDerivative J hg j Y p u) =
      let x := extChartAt J p p
      let v := chartD J p p u
      fderiv ℝ f x (fderiv ℝ Z x v) + fderiv ℝ (fderiv ℝ f) x v (Z x) +
        christoffel (hg.representative (j p)) (f x) (fderiv ℝ f x v) (fderiv ℝ f x (Z x)) := by
  let χ := extChartAt J p
  let x := χ p
  let V (z : N) := chartD I (j p) (j z) (mfderiv J I j z (Y z))
  let W₀ (y : X) := fderiv ℝ f y (Z y)
  have hc := mem_extChartAt_source (I := J) p
  have he : V =ᶠ[𝓝 p] W₀ ∘ χ := by
    filter_upwards [extChartAt_source_mem_nhds' hc,
      (continuousAt_extChartAt' hc).preimage_mem_nhds (B.isOpen.mem_nhds B.mem),
      (continuousAt_extChartAt' hc).preimage_mem_nhds (R.isOpen.mem_nhds R.mem)]
        with z hz hB hR
    rw [Function.comp_apply, show W₀ (χ z) = fderiv ℝ f (χ z) (Z (χ z)) from rfl,
      B.eval hz hB, R.deriv hz hR (L.smooth.mdifferentiable (by simp) z)]
  have hd := ((R.smooth.fderiv_of_isOpen R.isOpen (m := ∞) (by simp)).contDiffAt
    (R.isOpen.mem_nhds R.mem)).differentiableAt (by simp)
  have hz := (B.smooth.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt (by simp)
  have hw := hd.hasFDerivAt.clm_apply hz.hasFDerivAt
  have hχ : MDifferentiableAt J 𝓘(ℝ,X) χ p := mdifferentiableAt_extChartAt (mem_chart_source K p)
  have hW : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,E) W₀ (χ p) := hw.differentiableAt.mdifferentiableAt
  have hm := he.mfderiv_eq (I := J) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp _ hW hχ, mfderiv_eq_fderiv] at hm
  let d : TangentSpace J p →L[ℝ] E := mfderiv J 𝓘(ℝ,E) V p
  have hd' : d = (fderiv ℝ W₀ x).comp (chartD J p p) := hm
  let e := chartD I (j p) (j p)
  let Γ := christoffel (hg.representative (j p))
  change e (e.inverse (d u + Γ (extChartAt I (j p) (j p))
    (e (mfderiv J I j p u)) (V p))) = _
  have hi : e.IsInvertible := chartD_invertible I (mem_extChartAt_source _)
  rw [hi.self_apply_inverse, hd', ContinuousLinearMap.comp_apply, he.eq_of_nhds]
  dsimp only [W₀, x, χ, Function.comp_apply]
  rw [hw.fderiv, R.agrees _ hc R.mem, R.deriv hc R.mem (L.smooth.mdifferentiable (by simp) p) u]
  rfl

include L in
theorem defect_coords (hg : SmoothMetric I g) (hh : SmoothMetric J (inducedField J I j g))
    (R : ChartRepresentative J I j p (j p) p f W)
    (B : VectorRepresentative J Y p p Z W') (u : TangentSpace J p) :
    chartD I (j p) (j p) (tangentDerivative J hg j Y p u -
      mfderiv J I j p (hh.vectorDerivative Y p u)) =
        Immersion.defect f (hh.representative p) (hg.representative (j p)) (extChartAt J p p)
          (chartD J p p u) (chartD J p p (Y p)) := by
  have hp := mem_extChartAt_source (I := J) p
  rw [map_sub, L.derivative_coords hg R B,
    ← R.deriv hp R.mem (L.smooth.mdifferentiable (by simp) p), SmoothMetric.vectorDerivative,
    B.vectorDerivativeInChart_apply hp, (chartD_invertible J hp).self_apply_inverse,
    Immersion.defect, ← B.eval hp B.mem]
  dsimp only
  rw [map_add]
  abel

end Level
end Curvature.Connection
