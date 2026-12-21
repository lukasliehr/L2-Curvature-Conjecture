import Curvature.Registration.ClockInverse.Change
import Curvature.Registration.Physical

/-!
# Clock-preserving local inverses on a physical slab

In `st:fd034-2:clock-inverse`, extend only the spatial component
of the map in a clock chart, retaining real time in the first slot.
The inverse function theorem applies to this open germ. Preservation
of time makes the restriction of its inverse a relative inverse on
the slab, with smooth extensions in both directions.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration.Physical

open Harmonic (X)
open Temporal (Leaf inclusion Model ClockChart)
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "A" => 𝓘(ℝ,Model)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : Physical I g J t F a b γ)

variable {Z : M → X} {p : M}

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M]
  [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
private theorem spatial_extension (c : ClockChart I J t p)
    (hZ : HasChartExtensions I S Z) :
    ∃ (f : Model → X) (W : Set Model), IsOpen W ∧ c.e p ∈ W ∧ W ⊆ c.W ∧
      ContDiffOn ℝ ∞ f W ∧ ∀ q ∈ c.e.source, c.e q ∈ W → f (c.e q) = Z q := by
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨ψ,U,ho,hm,hψ,he⟩ := c.inverse p c.mem p hp
  obtain ⟨f,V,B⟩ := hZ p p (Z p) hp (mem_extChartAt_source _)
  let W := (U ∩ ψ ⁻¹' V) ∩ c.W
  have hw : IsOpen W := (hψ.continuousOn.isOpen_inter_preimage ho B.isOpen).inter c.isOpen
  have hx : c.e p ∈ W := by
    refine ⟨⟨hm,?_⟩,c.mem_W c.mem⟩
    rw [mem_preimage,(he _ (c.e.map_source c.mem) hm).2,c.e.left_inv c.mem]
    exact B.mem
  refine ⟨f ∘ ψ,W,hw,hx,inter_subset_right,B.smooth.comp
    (hψ.mono (fun _ hz => hz.1.1)) (fun _ hz => hz.1.2),fun q hq hz => ?_⟩
  obtain ⟨ha,hb⟩ := he _ (c.e.map_source hq) hz.1.1
  rw [c.e.left_inv hq] at ha hb
  have hmem : extChartAt I p q ∈ V := by rw [← hb]; exact hz.1.2
  rw [Function.comp_apply,hb,B.agrees _ ha hmem,extChartAt_model_space_eq_id]
  rfl

include h in
theorem clock_inverse (hs : h.Smooth) (hZ : HasChartExtensions I S Z)
    (hd : (mfderiv I A (fun q => (t q,Z q)) p).IsInvertible) :
    ∃ c : ClockChart I J t p, ⇑c.e = fun q => (t q,Z q) := by
  obtain ⟨c⟩ := h.space.clockChart hs.1.clock p
  obtain ⟨f,W,ho,hm,hW,hf,he⟩ := spatial_extension c hZ
  let G := fun y : Model => (y.1,f y)
  have hc : ContDiffOn ℝ ∞ G W := contDiffOn_fst.prodMk hf
  have hcomp : (fun q => (t q,Z q)) =ᶠ[𝓝 p] G ∘ c.e := by
    filter_upwards [c.open_source.eventually_mem c.mem,
      (c.smooth c.mem).continuousAt.preimage_mem_nhds (ho.mem_nhds hm)] with q hq hw
    exact Prod.ext (c.time q hq).symm (he _ hq hw).symm
  have hg := ((hc.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)).mdifferentiableAt
  have hder := hcomp.mfderiv_eq (I := I) (I' := A)
  rw [mfderiv_comp _ hg ((c.smooth c.mem).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hder
  have hi : Function.Injective (fderiv ℝ G (c.e p)) := by
    have H := (c.invertible h.space.slab.dimension c.mem).surjective
    intro x y
    obtain ⟨u,rfl⟩ := H x
    obtain ⟨v,rfl⟩ := H y
    intro huv
    exact congrArg (mfderiv I A c.e p) (hd.injective (by rw [hder]; exact huv))
  obtain ⟨φ,hφ,hp,hsub,h₁,h₂⟩ := smoothLocalInverse_of_injective ho hm hc (by simp) hi
  refine c.change_space Z φ hp (hsub.trans hW) h₁ h₂ (fun y => ?_) (fun q hq hw => ?_)
  · rw [hφ]
  · rw [hφ]
    exact he _ hq (hsub hw)

theorem clock_homeomorph (hs : h.Smooth) (hZ : HasChartExtensions I S Z)
    (hd : (mfderiv I A (fun q => (t q,Z q)) p).IsInvertible) :
    ∃ e : OpenPartialHomeomorph M (J × X), p ∈ e.source ∧
      (∀ q, e q = (⟨t q,h.space.slab.values q⟩,Z q)) ∧
      ContMDiffOn I A ∞ (fun q => (t q,Z q)) e.source ∧
      ∃ (V : Set Model) (P : Model → M), IsOpen V ∧
        e.target = (fun z : J × X => (z.1.val,z.2)) ⁻¹' V ∧
        (∀ z : J × X, e.symm z = P (z.1.val,z.2)) ∧
        ContMDiffOn A I ∞ P (V ∩ (J.carrier ×ˢ univ)) := by
  obtain ⟨c,he⟩ := h.clock_inverse hs hZ hd
  refine ⟨c.relative h.space.slab.values,c.mem,fun q => ?_,?_,c.W,c.e.symm,c.isOpen,
    rfl,fun _ => rfl,?_⟩
  · exact Prod.ext rfl (congrArg (fun z : Model => z.2) (congrFun he q))
  · rw [← he]
    exact fun _ hq => (c.smooth hq).contMDiffWithinAt
  · rw [← c.target]
    exact c.inverse_smooth

end Curvature.Registration.Physical
