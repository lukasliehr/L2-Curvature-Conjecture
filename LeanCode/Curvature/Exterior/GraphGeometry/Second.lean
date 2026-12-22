import Curvature.Exterior.GraphGeometry.Isometry

/-!
# Transport of the signed second form

For `st:fd094-1:graph-domain`, a normal extension allows ordinary
ambient differentiation at either face. On the spatial slice the
pushed extension agrees locally with the actual graph normal, so
their ordinary spatial derivatives agree.
-/

open Filter Metric Set
open scoped Matrix.Norms.L2Operator ContDiff Topology

namespace Curvature.Exterior.Comparison

open Einstein (X SpatialVector point metric)
open Einstein.CanonicalData (sliceIn sliceIn_axis)
open Einstein.BottomConstraints (ambient domain second Data NormalExtension)
open Sobolev (axis)

private theorem second_pair {s : ℝ} {n : X → ℝ} {g : X → Einstein.Sym 3} {x : X}
    (A : NormalExtension s univ n g) (d : Data s univ n g) (hx : x ∈ domain s univ ∩ A.V)
    (v w : SpatialVector) :
    -ambient A.N A.G x (fderiv ℝ (Einstein.BottomConstraints.normal A.N) x (point 0 v) +
        Chart.christoffel (ambient A.N A.G) x (point 0 v) (Einstein.BottomConstraints.normal A.N x)) (point 0 w) =
      RicciCoordinates.form (second (domain s univ) n g x) v w := by
  let L := (fderiv ℝ (Einstein.BottomConstraints.normal A.N) x +
    (Chart.christoffel (ambient A.N A.G) x).flip (Einstein.BottomConstraints.normal A.N x)).comp sliceIn
  have he : RicciCoordinates.form (second (domain s univ) n g x) =
      -((ambient A.N A.G x).bilinearComp L sliceIn) := by
    refine Graph.axis_ext fun i => Graph.axis_ext fun k => ?_
    refine (RicciCoordinates.form_axis _ i k).trans ?_
    unfold L
    rw [A.second_eq d hx,neg_apply,neg_apply,
      ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.comp_apply,sliceIn_axis,sliceIn_axis]
    rfl
  rw [he]
  rfl

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector} {C : ℕ → ℝ}
    (d : Comparison p η f j c τ M C)
    {Y : ℝ × SpatialVector → SpatialVector} (hi : GraphInverse (width f j) d.projection Y)
    {t : ℝ} (ht : t ∈ Icc 0 (width f j)) {z : SpatialVector} (hz : z ∈ ball (0 : SpatialVector) (3/8))

include hi ht hz

private theorem graph_normal_germ
    (A : NormalExtension (width f j) univ (f.n ∘ placement (radius j) c)
      (f.g ∘ placement (radius j) c))
    {F : X → X} {U : Set X} (ho : IsOpen U) (hu : point t (Y (t,z)) ∈ U) (ha : U ⊆ A.V)
    (hd : EqOn (fderiv ℝ F) (fderivWithin ℝ d.F (source f j)) (source f j ∩ U)) :
    d.graphNormal Y t =ᶠ[𝓝 z] (fun y => fderiv ℝ F y (Einstein.BottomConstraints.normal A.N y)) ∘
      (fun w => point t (Y (t,w))) := by
  have hc := (d.graph_source_deriv hi ht hz).continuousAt
  filter_upwards [isOpen_ball.mem_nhds hz,hc.preimage_mem_nhds (ho.mem_nhds hu)] with w hw hw'
  have hs : point t (Y (t,w)) ∈ source f j := d.graph_source hi ht hw
  have hv : point t (Y (t,w)) ∈ A.V := ha hw'
  have hn : Einstein.BottomConstraints.normal A.N (point t (Y (t,w))) = scaledNormal f j c (point t (Y (t,w))) := by
    rw [Einstein.BottomConstraints.normal,A.lapse_eq ⟨⟨hs.1,mem_univ _⟩,hv⟩]
    rfl
  rw [Function.comp_apply,hd ⟨hs,hw'⟩,hn]
  rfl

/-- In both slots the spatial relabelling acts by its actual differential.
The sign is the one determined by the pushed future unit normal. -/
theorem graph_second_pullback (v w : SpatialVector) :
    -metric d.G (d.graph Y t z)
        (fderiv ℝ (d.graphNormal Y t) z v +
          Chart.christoffel (metric d.G) (d.graph Y t z)
            (d.graphTangent Y t z v) (d.graphNormal Y t z))
        (d.graphTangent Y t z w) =
      RicciCoordinates.form (second (domain (width f j) univ)
        (f.n ∘ placement (radius j) c) (f.g ∘ placement (radius j) c) (point t (Y (t,z))))
          (fderiv ℝ (fun u => Y (t,u)) z v) (fderiv ℝ (fun u => Y (t,u)) z w) := by
  let x := point t (Y (t,z))
  let L := fderiv ℝ (fun u => Y (t,u)) z
  have hx : x ∈ source f j := d.graph_source hi ht hz
  have hD : x ∈ domain (width f j) univ := ⟨hx.1,mem_univ _⟩
  have D := Rescale.data (radius_pos j) c d.input.geometry
  obtain ⟨A,ha⟩ := D.extension hD
  obtain ⟨F,U,V,hu,ha',P,hf,hd⟩ := d.graph_pullback_extension hx A ha
  have hs : x ∈ source f j ∩ U := ⟨hx,hu⟩
  have hN : ContDiffOn ℝ ∞ (Einstein.BottomConstraints.normal A.N) A.V :=
    (A.lapse.inv fun y hy => (A.positive y hy).ne').smul contDiffOn_const
  have hn := (hN.contDiffAt (A.openSet.mem_nhds ha)).differentiableAt (by simp)
  let B : X → X := fun y => fderiv ℝ F y (Einstein.BottomConstraints.normal A.N y)
  have hb : DifferentiableAt ℝ B x :=
    ((P.contDiffAt_fderiv hs).differentiableAt (by simp)).clm_apply hn
  have he := d.graph_normal_germ hi ht hz A P.source.isOpen hu ha' hd
  have hn' : d.graphNormal Y t z = fderiv ℝ F x (Einstein.BottomConstraints.normal A.N x) := he.eq_of_nhds
  have hdn : fderiv ℝ (d.graphNormal Y t) z v = fderiv ℝ B x (point 0 (L v)) := by
    have H := hb.hasFDerivAt.comp z (f := fun u => point t (Y (t,u)))
      (d.graph_source_deriv hi ht hz)
    rw [he.fderiv_eq]
    exact DFunLike.congr_fun H.fderiv v
  have hg : d.graph Y t z = F x := (d.graph_eq hi ht hz).trans (hf hs).symm
  have htang (u) : d.graphTangent Y t z u = fderiv ℝ F x (point 0 (L u)) := by
    rw [hd hs]
    exact d.graph_pushforward hi ht hz u
  rw [hg,htang,htang,hn',hdn]
  exact (pushed_second P hs hn (point 0 (L v)) (point 0 (L w))).trans
    (second_pair A D ⟨hD,ha⟩ (L v) (L w))

end Curvature.Exterior.Comparison
