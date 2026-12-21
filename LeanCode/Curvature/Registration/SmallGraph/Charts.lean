import Curvature.Registration.SmallGraph.Strip

/-!
# Smooth spatial charts through either time face

For `st:fe001-1:graphs` each slice is a genuine chart on the leaf.
The inverse is locally the restriction of the clock inverse even at
an included time face. The order of differentiation along the strip
uses only spatial directions.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P]

variable {h : Physical I g J t F 0 T γ} {c : J} {R : Reference P}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}

namespace SmallGraph

open Sobolev (axis)

variable {d : Setting h c R} {f : Registered d} {a B A ε b : ℝ} {pstar : X → M}
    {ψ : Model → M} {η : Model → ℝ}

open Metric

variable {φ : Model → M} {κ : Model → ℝ} (ctrl : Control f a ε A B pstar)
    (br : Branch I g t f.Y R.G R.ν d.U₁ (margin f a) pstar 0 T ψ η)
    (ext : Crossing.Conclusion f 4 5 0 4 4 ψ η φ κ)

theorem label_regular (h : Physical I g J t F 0 T γ) (hs : h.Smooth) :
    ContMDiff I S ∞ h.param.label := by
  intro p
  let e := chartAt X (h.param.label p)
  have he : e ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas _
  have hx : h.param.label p ∈ e.source := mem_chart_source _ _
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨G,U,ho,hm,hG,hh⟩ := hs.2 e he p hx p hp
  have hc := (hG.snd.contDiffAt (ho.mem_nhds hm)).contMDiffAt.comp p
    (contMDiffAt_extChartAt (I := I) (x := p))
  have hi := contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)
  have h₀ : (Prod.snd ∘ G ∘ extChartAt I p) p = e (h.param.label p) :=
    congrArg Prod.snd (hh p hp hm).2
  rw [← h₀] at hi
  apply (hi.comp p hc).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds' hp,
    (continuousAt_extChartAt' hp).preimage_mem_nhds (ho.mem_nhds hm)] with q hq hu
  simp only [Function.comp_apply,(hh q hq hu).2,e.left_inv (hh q hq hu).1]

include ctrl ext

theorem slice_smooth {s : ℝ} (hs : s ∈ Icc 0 T) :
    ContMDiffOn S I ∞ (fun x => φ (s,x)) (ball 0 3) := by
  intro x hx
  have hz := strip_subset ctrl (show (s,x) ∈ strip T from ⟨hs,hx⟩)
  obtain ⟨e,he,hm,hl⟩ := ext.inverse _ hz
  let g := fun y : X => (s,y)
  have hg : ContMDiff S 𝓘(ℝ,Model) ∞ g :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hw : MapsTo g (ball 0 3) (ballDomain 0 T (radius 4 5 T)) :=
    fun y hy => strip_subset ctrl (show (s,y) ∈ strip T from ⟨hs,hy⟩)
  have hc : ∀ᶠ y in 𝓝 x, g y ∈ e.e.target ∧ e.e.symm (g y) = φ (g y) :=
    (tendsto_nhdsWithin_iff.mpr ⟨hg.continuous.continuousAt.tendsto,
      (isOpen_ball.eventually_mem hx).mono (fun y hy => hw hy)⟩).eventually hl
  obtain ⟨U,hu,ho,hm'⟩ := _root_.mem_nhds_iff.mp hc
  have h₀ : ContMDiffOn S I ∞ (e.e.symm ∘ g) U :=
    e.inverse_smooth.comp hg.contMDiffOn fun y hy => (hu hy).1
  apply ((h₀.contMDiffAt (ho.mem_nhds hm')).congr_of_eventuallyEq ?_).contMDiffWithinAt
  exact hc.mono fun y hy => hy.2.symm

theorem height_smooth {s : ℝ} (hs : s ∈ Icc 0 T) :
    ContDiffOn ℝ ∞ (fun x => κ (s,x)) (ball (0:X) 3) := by
  let L : Target →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hc := (L.contDiff.contMDiff.comp f.solution.smooth).comp_contMDiffOn
    (slice_smooth ctrl ext hs)
  apply (contMDiffOn_iff_contDiffOn.mp hc).congr
  intro x hx
  exact (congrArg (fun y : Target => y 0)
    (ext.on_ball.value _ (strip_subset ctrl (show (s,x) ∈ strip T from ⟨hs,hx⟩)))).symm

include br in
theorem slice_chart (s : J) :
    ∃ χ : OpenPartialHomeomorph (Leaf J t s) X, χ ∈ maximalAtlas S ∞ (Leaf J t s) ∧
      χ.source = inclusion J t s ⁻¹' (φ '' strip T) ∧ χ.target = ball 0 3 ∧
      (∀ p : Leaf J t s, χ p = spatial f.Y p.val) ∧
      ∀ x ∈ ball (0:X) 3, (χ.symm x).val = φ (s.val,x) := by
  let U := inclusion J t s ⁻¹' (φ '' strip T)
  let y (p : Leaf J t s) := spatial f.Y p.val
  let z (x : X) := h.slice s (h.param.label (φ (s.val,x)))
  have hs : s.val ∈ Icc 0 T := h.interval.le s.property
  have ho : IsOpen U := (strip_registration ctrl br ext).openSet.preimage
    (h.space.slab.smooth s).continuous
  have hy : ContMDiff S S ∞ y := (spatial_smooth f.solution.smooth).comp (h.space.slab.smooth s)
  have hz : ContMDiffOn S S ∞ z (ball 0 3) :=
    ((h.slice s).contMDiff.comp (label_regular h d.smooth)).comp_contMDiffOn
      (slice_smooth ctrl ext hs)
  have he (x : X) (hx : x ∈ ball (0:X) 3) : (z x).val = φ (s.val,x) := by
    let p : Leaf J t s := ⟨φ (s.val,x),ext.on_ball.time _
      (strip_subset ctrl (show (s.val,x) ∈ strip T from ⟨hs,hx⟩))⟩
    exact congrArg Subtype.val (h.param.map_label s p)
  have hyz (x) (hx : x ∈ ball (0:X) 3) : y (z x) = x := by
    unfold y
    rw [he x hx]
    exact congrArg Prod.snd (ext.on_ball.left _
      (strip_subset ctrl (show (s.val,x) ∈ strip T from ⟨hs,hx⟩)))
  have hzy (p : Leaf J t s) (hp : p ∈ U) : y p ∈ ball (0:X) 3 ∧ z (y p) = p := by
    obtain ⟨⟨u,x⟩,hu,hp'⟩ := hp
    change φ (u,x) = p.val at hp'
    have hh := ext.on_ball.left _ (strip_subset ctrl hu)
    rw [hp'] at hh
    have hu' : s.val = u := p.property.symm.trans (congrArg Prod.fst hh)
    have hx : y p = x := congrArg Prod.snd hh
    rw [hx]
    exact ⟨hu.2,Subtype.ext ((he x hu.2).trans ((congrArg (fun r => φ (r,x)) hu').trans hp'))⟩
  let χ : OpenPartialHomeomorph (Leaf J t s) X := {
    toFun := y
    invFun := z
    source := U
    target := ball 0 3
    map_source' := fun p hp => (hzy p hp).1
    map_target' := fun x hx => ⟨(s.val,x),⟨hs,hx⟩,(he x hx).symm⟩
    left_inv' := fun p hp => (hzy p hp).2
    right_inv' := hyz
    open_source := ho
    open_target := isOpen_ball
    continuousOn_toFun := hy.continuous.continuousOn
    continuousOn_invFun := hz.continuousOn }
  exact ⟨χ,(mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨hy.contMDiffOn,hz⟩,
    rfl,rfl,fun _ => rfl,he⟩

end SmallGraph
end Curvature.Registration
