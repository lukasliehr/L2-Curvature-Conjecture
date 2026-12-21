import Curvature.Registration.GraphMetric

/-!
# The spatial derivative and induced metric of a graph

The horizontal inequalities in st:fd034-2:graph-metric can be
read as bounds on the actual spatial operator norm and on the
metric pulled back from the full time leaf. The spatial domain is
a neighborhood even at a time endpoint.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A" => 𝓘(ℝ,Model)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

namespace GraphMetric

theorem relative_slice {D : Set Model} {J : Time.Domain} {s : J} {x : X}
    (hD : D ∈ 𝓝[J.carrier ×ˢ (univ : Set X)] (s.val,x)) :
    ∀ᶠ y in 𝓝 x, (s.val,y) ∈ D := by
  let i : X → Model := fun y => (s.val,y)
  have hc : Continuous i := continuous_const.prodMk continuous_id
  have ht : Tendsto i (𝓝 x) (𝓝[J.carrier ×ˢ (univ : Set X)] (s.val,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt,Eventually.of_forall
      (fun _ => ⟨s.property,mem_univ _⟩)⟩
  exact ht hD

variable {d} {P : Model → M} {η : Model → ℝ} {D : Set Model}
    {Φ : M → M'} {s : J} {x : X}

private theorem corestrict_at (d : MatchedData p I g J t F γ I' g' J' τ)
    {f : X → Leaf J t s} (hf : ContMDiffAt S I ∞ (inclusion J t s ∘ f) x) :
    ContMDiffAt S S ∞ f x := by
  have hc : ContinuousAt f x := tendsto_subtype_rng.mpr hf.continuousAt
  obtain ⟨c,χ,hχ,hx,he⟩ := d.physical.space.inclusion_chart s (f x)
  have hc' : ContMDiffAt S A ∞ (c.e ∘ (inclusion J t s ∘ f)) x :=
    (c.smooth c.mem).comp x hf
  have hχ' : ContMDiffAt S S ∞ (χ ∘ f) x := by
    have hp : ContMDiff A S ∞ (Prod.snd : Model → X) := contDiff_snd.contMDiff
    apply ((hp _).comp x hc').congr_of_eventuallyEq
    filter_upwards [hc.eventually he] with y hy
    exact (congrArg Prod.snd hy).symm
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)).comp x hχ'
    ).congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (χ.open_source.mem_nhds hx)] with y hy
  exact (χ.left_inv hy).symm

theorem Estimates.slope_norm (h : Estimates d P η Φ D (s.val,x))
    (hD : D ∈ 𝓝[J.carrier ×ˢ (univ : Set X)] (s.val,x))
    (hη : DifferentiableWithinAt ℝ η D (s.val,x)) :
    ‖fderiv ℝ (fun y : X => η (s.val,y)) x‖ ≤
      5 * Real.sqrt p.M * Real.sqrt (Boost.value I I' g g' t τ Φ (P (s.val,x)) - 1) := by
  let i : X → Model := fun y => (s.val,y)
  have hi : HasFDerivAt i (ContinuousLinearMap.inr ℝ ℝ X) x :=
    (hasFDerivAt_const (𝕜 := ℝ) s.val x).prodMk (hasFDerivAt_id _)
  have H := hη.hasFDerivWithinAt.comp_hasFDerivAt_of_eq x hi (relative_slice (s := s) hD) rfl
  change ‖fderiv ℝ (η ∘ i) x‖ ≤ _
  rw [H.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Real.norm_eq_abs]
  exact h.slope v

theorem Estimates.metric_leaf (h : Estimates d P η Φ D (s.val,x))
    (hD : D ∈ 𝓝[J.carrier ×ˢ (univ : Set X)] (s.val,x))
    (hP : ContMDiffWithinAt A I ∞ P D (s.val,x)) (ht : EqOn (t ∘ P) Prod.fst D) :
    ∃ f : X → Leaf J t s, ContMDiffAt S S ∞ f x ∧
      (inclusion J t s ∘ f =ᶠ[𝓝 x] fun y => P (s.val,y)) ∧
      (∀ v : X, mfderiv S I (inclusion J t s) (f x) (mfderiv S S f x v) =
        mfderivWithin A I P D (s.val,x) (0,v)) ∧
      ∀ v : X, let G := inducedField S S f (inducedField S I (inclusion J t s) g)
        p.G⁻¹ * ‖v‖ ^ 2 ≤ G x v v ∧ G x v v ≤ p.M * ‖v‖ ^ 2 := by
  classical
  let i : X → Model := fun y => (s.val,y)
  let W := i ⁻¹' D
  have hW : W ∈ 𝓝 x := relative_slice (s := s) hD
  have hv : ∀ y ∈ W, t (P (i y)) = s.val := fun _ hy => ht hy
  let f : X → Leaf J t s := fun y =>
    if hy : y ∈ W then ⟨P (i y),hv y hy⟩ else ⟨P (i x),hv x (mem_of_mem_nhds hW)⟩
  have he : inclusion J t s ∘ f =ᶠ[𝓝 x] P ∘ i := by
    filter_upwards [hW] with y hy
    simp only [Function.comp_apply,f,dif_pos hy]
    rfl
  have hi : HasFDerivAt i (ContinuousLinearMap.inr ℝ ℝ X) x :=
    (hasFDerivAt_const (𝕜 := ℝ) s.val x).prodMk (hasFDerivAt_id _)
  have hs : ContMDiff S A ∞ i := (contDiff_const.prodMk contDiff_id).contMDiff
  have hm : MapsTo i W D := mapsTo_preimage _ _
  have hp : ContMDiffWithinAt A I ∞ P D (i x) := hP
  have hc : ContMDiffAt S I ∞ (P ∘ i) x :=
    (hp.comp x (hs x).contMDiffWithinAt hm).contMDiffAt hW
  have hf : ContMDiffAt S S ∞ f x := corestrict_at d (hc.congr_of_eventuallyEq he)
  have hu := (uniqueDiffWithinAt_of_mem_nhds (𝕜 := ℝ) hW).uniqueMDiffWithinAt
  have H := mfderivWithin_comp x (hp.mdifferentiableWithinAt (by simp))
    hi.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hm hu
  rw [mfderivWithin_of_mem_nhds hW,mfderivWithin_of_mem_nhds hW,mfderiv_eq_fderiv,hi.fderiv,
    ← he.mfderiv_eq,mfderiv_comp _ ((d.physical.space.slab.smooth s).mdifferentiable
    (by simp) _) (hf.mdifferentiableAt (by simp))] at H
  refine ⟨f,hf,he,fun v => DFunLike.congr_fun H v,?_⟩
  intro v
  have hd : mfderiv S I (inclusion J t s) (f x) (mfderiv S S f x v) =
      mfderivWithin A I P D (s.val,x) (0,v) := DFunLike.congr_fun H v
  have he' : inclusion J t s (f x) = P (s.val,x) := he.eq_of_nhds
  dsimp only
  rw [inducedField_apply,inducedField_apply,hd,he']
  exact h.metric v

end GraphMetric
end Curvature.Registration
