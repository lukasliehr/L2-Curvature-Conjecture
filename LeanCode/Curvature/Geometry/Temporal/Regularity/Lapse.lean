import Curvature.Geometry.Temporal.Regularity.Projection

/-!
# Spatial derivatives of the lapse

For `st:fd010-1:normal-regularity`, recover the lapse as minus the
pairing of the regular normal with the velocity. After each spatial
differentiation the expression is still a regular linear form applied
to a time derivative, now on a product space. Thus all spatial
derivatives are jointly continuous with just one time derivative of X.
-/

open Filter Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Parameter
open Sobolev (Domain axis)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} {I : Set ℝ} {U : Set (Domain d)}
    {L : ℝ × Domain d → E →L[ℝ] F} {f : ℝ × Domain d → E}

theorem Regular.spatial_time_apply (hL : Regular I U L) (hf : Regular I U f)
    (l : List (Fin d)) :
    ContinuousOn (spatial l (fun z => L z (time I f z))) (I ×ˢ U) := by
  induction l using List.reverseRecOn generalizing E with
  | nil => exact hL.base.continuous.clm_apply hf.base.continuousTime
  | append_singleton l i ih =>
    let A := fun z => ((Parameter.space i L z).comp (ContinuousLinearMap.fst ℝ E E)) +
      ((L z).comp (ContinuousLinearMap.snd ℝ E E))
    let g := fun z => (f z,Parameter.space i f z)
    have hA : Regular I U A :=
      ((hL.space i).clm_comp (hL.const (ContinuousLinearMap.fst ℝ E E))).add
        (hL.clm_comp (hL.const (ContinuousLinearMap.snd ℝ E E)))
    have hg : Regular I U g := hf.prod (hf.space i)
    rw [spatial_append]
    apply (ih hA hg).congr
    apply spatial_congr hL.openSpace
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have he : time I g (t,x) = (time I f (t,x),time I (Parameter.space i f) (t,x)) :=
      ((hf.base.hasTime t ht x hx).prodMk ((hf.space i).base.hasTime t ht x hx)).derivWithin
        (hf.uniqueDiff _ ht)
    have hd : HasLineDerivAt ℝ (fun y => L (t,y) (time I f (t,y)))
        (Parameter.space i L (t,x) (time I f (t,x)) + L (t,x) (time I (Parameter.space i f) (t,x))) x (axis i) := by
      have hu := HasDerivAt.clm_apply (hL.base.hasSpace i t ht x hx) (hf.space_time i ht hx)
      simpa only [zero_smul,add_zero] using! hu
    change lineDeriv ℝ (fun y => L (t,y) (time I f (t,y))) x (axis i) = A (t,x) (time I g (t,x))
    rw [he]
    exact hd.lineDeriv

end Curvature.Parameter

namespace Curvature.Temporal.Parametrization

open Harmonic (X)
open Parameter (OnBoxes Regular time spatial)
open Chart (Form)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (P : Parametrization I g J t F) (h : Space I g J t)
    {χ : OpenPartialHomeomorph N X} {a : M} {K : Set ℝ} {V : Set X}

include P h

omit [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem lapse_pairing (hK : K.OrdConnected) (hn : (interior K).Nonempty)
    (hs : K ×ˢ V ⊆ region I J F χ a) :
    EqOn (fun z => lapse I g t (inLabels F χ z)) (fun z =>
      let p := inLabels F χ z
      let B := chartMetric I g a (extChartAt I a p)
      let T := chartD I a p (normal I g t p)
      (-(B T)) (time K (extChartAt I a ∘ inLabels F χ) z)) (K ×ˢ V) := by
  rintro ⟨s,x⟩ hz
  let z : Model := (s,x)
  let p := inLabels F χ z
  have hk : K ⊆ J.carrier := fun r hr => (hs (show (r,x) ∈ K ×ˢ V from ⟨hr,hz.2⟩)).1.1
  have he : time K (extChartAt I a ∘ inLabels F χ) z =
      chartD I a p (normalVelocity I g t p) :=
    ((P.velocity s (hk hz.1) (χ.symm x) a (hs hz).2).mono hk).derivWithin
      (uniqueDiffOn_convex (hK.convex (𝕜 := ℝ)) hn _ hz.1)
  change lapse I g t p =
    (-chartMetric I g a (extChartAt I a p) (chartD I a p (normal I g t p)))
      (time K (extChartAt I a ∘ inLabels F χ) z)
  have hp : p ∈ (extChartAt I a).source := (hs hz).2
  rw [he,neg_apply,chartMetric_map I g hp,normalVelocity,map_smul,h.slab.unit,smul_eq_mul,
    mul_neg_one,neg_neg]

theorem lapse_spatial_continuous (hχ : χ ∈ maximalAtlas S ∞ N) (l : List (Fin 3)) :
    ContinuousOn (spatial l (fun z => lapse I g t (inLabels F χ z))) (J.carrier ×ˢ χ.target) := by
  letI := FiniteDimensional.complete ℝ E
  intro z hz
  let a := inLabels F χ z
  obtain ⟨K,V,hz',hK,hn,hv,hs,hh⟩ := P.region_box
    (show z ∈ region I J F χ a from ⟨hz,mem_extChartAt_source a⟩)
  have hB := P.ambient_metric_regular h hχ a K V hK hn hv hs
  have hT := P.normal_regular h hχ a K V hK hn hv hs
  have hX := P.regular χ hχ a K V hK hn hv hs
  have hc := ((hB.clm_apply hT).neg.spatial_time_apply hX l).congr
    (Parameter.spatial_congr hv (P.lapse_pairing h hK hn hs) l)
  exact (hc z hz').mono_of_mem_nhdsWithin (Parameter.box_mem hz' (hh _ hz'.1) hv)

theorem lapse_smooth (hχ : χ ∈ maximalAtlas S ∞ N) (s : ℝ) (ht : s ∈ J.carrier) :
    ContDiffOn ℝ ∞ (fun x => lapse I g t (inLabels F χ (s,x))) χ.target := by
  letI := FiniteDimensional.complete ℝ E
  apply χ.open_target.contDiffOn_iff.mpr
  intro x hx
  let a := inLabels F χ (s,x)
  obtain ⟨K,V,hz',hK,hn,hv,hs,_⟩ := P.region_box
    (show (s,x) ∈ region I J F χ a from ⟨⟨ht,hx⟩,mem_extChartAt_source a⟩)
  have hB := P.ambient_metric_regular h hχ a K V hK hn hv hs
  have hT := P.normal_regular h hχ a K V hK hn hv hs
  have hX := P.regular χ hχ a K V hK hn hv hs
  have hc := ((hB.clm_apply hT).neg.spatial_smooth hz'.1).clm_apply (hX.time_smooth hz'.1)
  exact (hc.congr (f₁ := fun y => lapse I g t (inLabels F χ (s,y)))
    (fun y hy => P.lapse_pairing h hK hn hs ⟨hz'.1,hy⟩)).contDiffAt (hv.mem_nhds hz'.2)

end Curvature.Temporal.Parametrization
