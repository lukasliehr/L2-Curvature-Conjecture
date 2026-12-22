import Curvature.Optical.AngularGeometry.RestrictedConnection

/-!
# The Levi-Civita connection of a spacelike submanifold

`st:fm114-1:metric-projection`, submanifolds. The restricted ambient connection on `TN|_P` is
metric. Its orthogonal projection to `TP` is the Levi-Civita connection of the induced metric. Only
the induced metric has to be positive definite. The ambient manifold may have a boundary face, so
this includes a cut in a time cap which has no boundary itself.
-/

open Module Finset Function Filter Bundle Set
open scoped Matrix Topology Manifold ContDiff
noncomputable section

namespace Curvature.Optical.AngularGeometry.Along

open Chart InducedConnection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {P N : Type*} [TopologicalSpace P] [TopologicalSpace N] [ChartedSpace H P] [ChartedSpace K N]
    [IsManifold J ∞ N] {h : BilinearField J N} {j : P → N} {p : P} [FiniteDimensional ℝ F]

omit [TopologicalSpace P] [IsManifold J ∞ N] [FiniteDimensional ℝ F] in
theorem entry_sum {ι : Type} [Fintype ι] (f : ι → P → ℝ) (e : ι → ∀ q, TangentSpace J (j q)) :
    entry J j p (fun q => ∑ i, f i q • e i q) = fun q => ∑ i, f i q • entry J j p (e i) q := by
  funext q
  simp only [entry,map_sum,map_smul]

/-- The Leibniz rule for a finite sum of vector-valued functions. -/
theorem mvfderiv_sum {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ι → P → ℝ}
    {e : ι → P → X} (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ,ℝ) (f i) p)
    (he : ∀ i, MDifferentiableAt I 𝓘(ℝ,X) (e i) p) (s : Finset ι) :
    MDifferentiableAt I 𝓘(ℝ,X) (fun q => ∑ i ∈ s, f i q • e i q) p ∧
      ∀ u : TangentSpace I p, mvfderiv I (fun q => ∑ i ∈ s, f i q • e i q) p u =
        ∑ i ∈ s, (mvfderiv I (f i) p u • e i p + f i p • mvfderiv I (e i) p u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨mdifferentiableAt_const,fun u => by
      rw [show mvfderiv I (fun _ : P => (0 : X)) p = 0 from mfderiv_const]
      rfl⟩
  | insert i s hi ih =>
    have h₁ := mvfderiv_comp₂ (hf i) (he i)
      ((isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℝ) (E := X)).hasFDerivAt (f i p,e i p))
    have h₂ := mvfderiv_comp₂ h₁.1 ih.1 (hasFDerivAt_fst.add hasFDerivAt_snd)
    simp only [Finset.sum_insert hi]
    refine ⟨h₂.1,fun u => (h₂.2 u).trans ?_⟩
    change mvfderiv I (fun q => f i q • e i q) p u + mvfderiv I _ p u = _
    rw [ih.2 u,h₁.2 u]
    refine congrArg (· + _) ?_
    change f i p • mvfderiv I (e i) p u + mvfderiv I (f i) p u • e i p = _
    rw [add_comm]

/-- The restricted connection in one direction. It obeys the Leibniz rule and is metric. -/
def rule (hh : SmoothMetric J h) (hj : MDifferentiableAt I J j p) (u : TangentSpace I p) :
    AmbientRule (Direction.tangent I u) (fun q => TangentSpace J (j q)) where
  form q := (ContinuousLinearMap.coeLM ℝ).comp (h (j q)).toLinearMap
  symm q := hh.symm (j q)
  has Z a := Smooth I J j p Z ∧ derivative I hh Z p u = a
  unique h k := h.2.symm.trans k.2
  congr {Y Z a} hY hZ := by
    have he : entry J j p Z =ᶠ[𝓝 p] entry J j p Y := hZ.mono fun q hq => congrArg _ hq
    refine ⟨(smooth_iff hj Z).mpr (((smooth_iff hj Y).mp hY.1).congr_of_eventuallyEq he),
      Eq.trans ?_ hY.2⟩
    have hd : mvfderiv I (entry J j p Z) p = mvfderiv I (entry J j p Y) p :=
      Filter.EventuallyEq.mfderiv_eq he
    rw [derivative,derivative,hd,show Z p = Y p from hZ.self_of_nhds]
  combine {ι _ f a e e'} hf he := by
    have hs := mvfderiv_sum (fun i => (hf i).1) (fun i => (smooth_iff hj _).mp (he i).1)
      Finset.univ
    rw [← entry_sum] at hs
    refine ⟨(smooth_iff hj _).mpr hs.1,?_⟩
    apply (chartD_invertible J (mem_extChartAt_source (I := J) (j p))).injective
    rw [derivative_chart,hs.2 u]
    simp only [map_sum,map_add,map_smul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (he i).2,derivative_chart,(hf i).2,smul_add,add_assoc]
    rfl
  metric {Y Z Y' Z'} hY hZ := by
    obtain ⟨V,B⟩ := hh.representative_spec (j p)
    set G := hh.representative (j p)
    let c (q : P) : F := extChartAt J (j p) (j q)
    have hc₀ := mdifferentiableAt_extChartAt (I := J) (mem_chart_source K (j p))
    have hc : MDifferentiableAt I 𝓘(ℝ,F) c p := MDifferentiableAt.comp p hc₀ hj
    have hG := ((B.metric.smooth.contDiffAt (B.metric.isOpen.mem_nhds B.mem)).differentiableAt
      (by simp)).hasFDerivAt
    have hGc := HasMFDerivAt.comp p (g := G) (f := c) (I' := 𝓘(ℝ,F)) hG.hasMFDerivAt
      hc.hasMFDerivAt
    have hv : mvfderiv I (fun q => G (c q)) p u =
        fderiv ℝ G (c p) (chartD J (j p) (j p) (mfderiv I J j p u)) :=
      (DFunLike.congr_fun hGc.mfderiv u).trans (congrArg (fderiv ℝ G (c p))
        (DFunLike.congr_fun (mfderiv_comp p hc₀ hj) u))
    have h₁ := mvfderiv_apply₂ hGc.mdifferentiableAt ((smooth_iff hj Y).mp hY.1)
    have h₂ := mvfderiv_apply₂ h₁.1 ((smooth_iff hj Z).mp hZ.1)
    have he : ∀ᶠ q in 𝓝 p, h (j q) (Y q) (Z q) = G (c q) (entry J j p Y q) (entry J j p Z q) := by
      filter_upwards [hj.continuousAt.preimage_mem_nhds
        ((chartAt K (j p)).open_source.mem_nhds (mem_chart_source K (j p))),
          hc.continuousAt.preimage_mem_nhds (B.metric.isOpen.mem_nhds B.mem)] with q hq hqV
      exact (B.eval (by rwa [extChartAt_source]) hqV _ _).symm
    refine (Direction.tangent I u).congr ⟨h₂.1,(h₂.2 u).trans ?_⟩ he
    have hb := mem_extChartAt_source (I := J) (j p)
    change _ = h (j p) Y' (Z p) + h (j p) (Y p) Z'
    rw [← B.eval hb B.mem,← B.eval hb B.mem,← hY.2,← hZ.2,derivative_chart,derivative_chart]
    set y' := mvfderiv I (entry J j p Y) p u
    set z' := mvfderiv I (entry J j p Z) p u
    set w := chartD J (j p) (j p) (mfderiv I J j p u)
    have h₃ : mvfderiv I (fun q => (G ∘ c) q (entry J j p Y q)) p u =
        G (c p) y' + fderiv ℝ G (c p) w (entry J j p Y p) :=
      (h₁.2 u).trans (congrArg (fun A : Form F => G (c p) y' + A (entry J j p Y p)) hv)
    rw [h₃]
    change G (c p) (entry J j p Y p) z' + (G (c p) y' + fderiv ℝ G (c p) w (entry J j p Y p))
      (entry J j p Z p) = G (c p) (y' + christoffel G (c p) w (entry J j p Y p)) (entry J j p Z p) +
        G (c p) (entry J j p Y p) (z' + christoffel G (c p) w (entry J j p Z p))
    simp only [add_apply,map_add]
    rw [B.metric.compatible B.mem]
    ring

variable [FiniteDimensional ℝ E] [IsManifold I ∞ P]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem push_entry {f : E → F} {D : Set E} (R : ChartRepresentative I J j p (j p) p f D)
    (hj : ContMDiff I J ∞ j) (Y : ∀ q : P, TangentSpace I q) :
    ∀ᶠ q in 𝓝 p, entry J j p (fun q => mfderiv I J j q (Y q)) q =
      fderiv ℝ f (extChartAt I p q) (entry I (id : P → P) p Y q) := by
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt p).preimage_mem_nhds
    (R.isOpen.mem_nhds R.mem)] with q hq hD
  exact (R.deriv hq hD ((hj q).mdifferentiableAt (by simp)) (Y q)).symm

variable [I.Boundaryless]

/-- The projection of the restricted ambient connection to `TP` is the Levi-Civita connection of
the induced metric, for every differentiable tangent field. -/
theorem push_derivative (hg : SmoothMetric I (inducedField I J j h)) (hh : SmoothMetric J h)
    (hj : ContMDiff I J ∞ j) {Y : ∀ q : P, TangentSpace I q}
    (hY : MDifferentiableAt I 𝓘(ℝ,E) (entry I (id : P → P) p Y) p) (u : TangentSpace I p) :
    Smooth I J j p (fun q => mfderiv I J j q (Y q)) ∧
      projection hg p (derivative I hh (fun q => mfderiv I J j q (Y q)) p u) =
        hg.vectorDerivative Y p u := by
  obtain ⟨f,D,V,R,hD,C⟩ := chart hg hh hj p
  have ha := mem_extChartAt_source (I := I) p
  have hd := (hj p).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I p) p :=
    mdifferentiableAt_extChartAt (mem_chart_source H p)
  have hφ : HasFDerivAt (fun x : E × E => fderiv ℝ f x.1 x.2) _
      (extChartAt I p p,entry I (id : P → P) p Y p) :=
    (((C.smooth_df R.mem).differentiableAt (by simp)).hasFDerivAt.comp
      (extChartAt I p p,entry I (id : P → P) p Y p) hasFDerivAt_fst).clm_apply hasFDerivAt_snd
  have hm := mvfderiv_comp₂ hc hY hφ
  have he : entry J j p (fun q => mfderiv I J j q (Y q)) =ᶠ[𝓝 p]
    fun q => fderiv ℝ f (extChartAt I p q) (entry I (id : P → P) p Y q) := push_entry R hj Y
  have hq : mvfderiv I (entry J j p fun q => mfderiv I J j q (Y q)) p = mvfderiv I
    (fun q => fderiv ℝ f (extChartAt I p q) (entry I (id : P → P) p Y q)) p := he.mfderiv_eq
  have hs : MDifferentiableAt I 𝓘(ℝ,F) (entry J j p fun q => mfderiv I J j q (Y q)) p :=
    hm.1.congr_of_eventuallyEq he
  refine ⟨(smooth_iff hd _).mpr hs,?_⟩
  apply (chartD_invertible I ha).injective
  rw [projection_entry R hg hh hj,derivative_chart,Current.tangent_derivative_apply]
  have hv : mvfderiv I (entry J j p fun q => mfderiv I J j q (Y q)) p u =
      fderiv ℝ f (extChartAt I p p) (mvfderiv I (entry I (id : P → P) p Y) p u) +
        fderiv ℝ (fderiv ℝ f) (extChartAt I p p) (chartD I p p u) (chartD I p p (Y p)) :=
    (DFunLike.congr_fun hq u).trans (hm.2 u)
  have hw : mvfderiv I (entry I (id : P → P) p Y) p u =
      fderivWithin ℝ (vectorEntry I p Y) (extChartAt I p).target (extChartAt I p p)
        (chartD I p p u) := (vector_entry_deriv hY u).symm
  rw [hv,hw,← R.deriv ha R.mem hd,← R.deriv ha R.mem hd,← R.agrees p ha R.mem,add_assoc,map_add,
    C.project_tangent R.mem,C.project_christoffel R.mem]

end Curvature.Optical.AngularGeometry.Along
