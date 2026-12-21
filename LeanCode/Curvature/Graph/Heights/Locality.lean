import Curvature.Graph.Heights.Equation

/-!
# Locality of the equation outside a changed patch

For `st:fd030-3:heights`, equality on any open set of labels
identifies the classical first jets there. Restriction and
uniqueness of weak derivatives identify the second jets almost
everywhere. Transfer the resulting equality through the finite
working cover before returning to geometric volume.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Graph.SmoothMap
noncomputable section

namespace Curvature.Graph.Heights

open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData chart_ae)
open Labels (Index label working read)
open SmoothMap (rep)
open Rectangle (pair)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E}
    {δ : ℝ} {D : JacobiData Y} {hd : δ ∈ Ico (-1/2:ℝ) 0}
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    {d : D.Member hg k} {W : Set Y}

omit [ConnectedSpace Y] [T2Space Y] in
theorem working_locality (S : Selection p E) (hg : IsRiemannian I g) (ho : IsOpen W)
    {f f' : Y → ℝ}
    (h : ∀ i, ∀ᵐ x ∂Weighted.vol (working S i), (label S i).symm x ∈ W →
      read S i f x = read S i f' x) :
    f =ᵐ[(Harmonic.volumeMeasure hg).restrict W] f' := by
  have hh (i : Index S) : ∀ᵐ y ∂Harmonic.volumeMeasure hg,
      y ∈ (label S i).source ∩ label S i ⁻¹' (working S i : Set X) → y ∈ W → f y = f' y := by
    let c := label S i
    have hc : ∀ᵐ y ∂(Harmonic.volumeMeasure hg).restrict c.source,
        c y ∈ working S i → y ∈ W → f y = f' y := by
      refine (chart_ae hg (Labels.label_atlas S i)).mpr ?_
      filter_upwards [ae_restrict_mem c.open_target.measurableSet,
        ae_restrict_of_ae ((ae_restrict_iff' (working S i).isOpen.measurableSet).mp (h i))]
        with x hx he
      rw [c.right_inv hx]
      exact he
    filter_upwards [(ae_restrict_iff' c.open_source.measurableSet).mp hc] with y hy h'
    exact hy h'.1 h'.2
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hh),ae_restrict_mem ho.measurableSet]
    with y hy hW
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((Labels.cover S).symm.subset (mem_univ y))
  exact hy i hi hW

theorem second_locality {Ω V : Weighted.Region} {f f' : X → ℝ}
    (hf : Weighted.LocalSobolev Ω 2 f) (hf' : Weighted.LocalSobolev Ω 2 f')
    (hs : V ≤ Ω) (he : EqOn f f' V) :
    Graph.second Ω f =ᵐ[Weighted.vol V] Graph.second Ω f' := by
  have he' : f =ᵐ[Weighted.vol V] f' :=
    (ae_restrict_mem V.isOpen.measurableSet).mono fun _ hx => he hx
  have hh := (Labels.restrict_hessian hf hs (g := f) EventuallyEq.rfl).symm.trans
    (Labels.restrict_hessian hf' hs he')
  filter_upwards [hh] with x hx
  rw [SmoothMap.second_eq,SmoothMap.second_eq,hx]

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Equation
variable {U : Set (Rectangle.Domain (D.core.XSpace δ))}
    {F : Rectangle.Domain (D.core.XSpace δ) → d.atlas.Y δ}
    (e : Equation S D hd d U F) {s : ℝ} {u v : D.core.XSpace δ}

include e in
theorem locality (hs : pair s u ∈ U) (ht : pair s v ∈ U) (ho : IsOpen W)
    (he : EqOn (rep D hd d u) (rep D hd d v) W) :
    d.atlas.yRepr δ (F (pair s u)) =ᵐ[d.atlas.μ.restrict W] d.atlas.yRepr δ (F (pair s v)) := by
  apply working_locality S hg ho
  intro i
  let c := label S i
  let f := read S i (rep D hd d u)
  let f' := read S i (rep D hd d v)
  let V : Weighted.Region := ⟨(working S i : Set X) ∩ c.symm ⁻¹' W,
    (c.continuousOn_symm.mono (Labels.working_target S i)).isOpen_inter_preimage
      (working S i).isOpen ho⟩
  have hv : V ≤ working S i := inter_subset_left
  have he' : EqOn f f' V := fun _ hx => he hx.2
  have hh := second_locality (SmoothMap.chart_local S D hd d i u)
    (SmoothMap.chart_local S D hd d i v) hv he'
  filter_upwards [e.formula i s u hs,e.formula i s v ht,
    ae_restrict_mem (working S i).isOpen.measurableSet,
    ae_restrict_of_ae ((ae_restrict_iff' V.isOpen.measurableSet).mp hh)] with x hu hv' hx hH hy
  have hx' : x ∈ V := ⟨hx,hy⟩
  have hx₀ : f =ᶠ[𝓝 x] f' := eventually_of_mem (V.isOpen.mem_nhds hx') he'
  have hj : inputPoint S D hd d i s u x = inputPoint S D hd d i s v x :=
    Prod.ext rfl (Prod.ext (congrArg (s + ·) (he' hx')) hx₀.fderiv_eq)
  have hq : inputHessian S D hd d i u x = inputHessian S D hd d i v x := hH hx'
  rw [hu,hv',hj,hq]

end Equation
end Curvature.Graph.Heights
