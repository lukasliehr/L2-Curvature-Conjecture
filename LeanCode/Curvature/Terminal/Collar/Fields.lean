import Curvature.Terminal.Collar.Ends
import Curvature.Terminal.Collar.Identity
import Curvature.Terminal.Collar.Local

/-!
# Label fields and end atlases over a window

For `st:fd198-1:attach-collar`, steps 2 and 4. Over a window the identity product of `K × N` has
the induced metric, the second form and the lapse of the given normal product at the translated
time, in the same labels. Hence an end atlas of the given spacetime near `v-σ` defines an end
atlas of the product near `v`, with the same weighted classes.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.Collar.Window

open Harmonic (X)
open NormalLapse (leaf)
open ShiftedMetric (model timeVector)
open Temporal (Leaf Parametrization Space)

attribute [local instance] Time.Domain.charts Time.Domain.manifold leafCharts leafManifold

local notation "S₃" => 𝓘(ℝ,X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold S₃ ∞ N] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] {J K : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × N → M}
    {G : BilinearField model (K × N)} {A : Time.Domain} {σ : ℝ}
    (W : Window G I g J t F A σ) (hG : IsLorentzian model G)
    (ht : ∀ z, clockSquare model G (clock K N) z < 0)
    (hn : ∀ z, normalVelocity model G (clock K N) z = (timeVector z.1,(0 : TangentSpace S₃ z.2)))
    (a : K) (P : Parametrization I g J t F)
include W

/-- The metrics of the leaves in the labels. -/
theorem label_metric {v : ℝ} (hv : v ∈ A.carrier) :
    (identity_parametrization hG ht hn a).metric v = P.metric (v-σ) := by
  funext x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  change inducedField S₃ model (leaf (points a) v) G x u w =
    inducedField S₃ I (leaf F (v-σ)) g x u w
  rw [leaf_points a ⟨v,W.sub hv⟩]
  exact (W.level_forms hG ht ⟨v,hv⟩ x u w).1

include hG in
/-- The lapse in the labels. -/
theorem label_lapse {v : ℝ} (hv : v ∈ A.carrier) (x : N) :
    lapse model G (clock K N) (points a (v,x)) = lapse I g t (F (v-σ,x)) := by
  rw [points_mem a (W.sub hv)]
  exact W.lapse_eq hG (⟨v,hv⟩,x)

variable [T2Space N] [SecondCountableTopology N] [Nonempty N] [∀ s : J, ChartedSpace X (Leaf J t s)]
    (h : Space I g J t)

/-- The second forms of the leaves in the labels. -/
theorem label_second {v : ℝ} (hv : v ∈ A.carrier) :
    (identity_parametrization hG ht hn a).second (space hG ht) v = P.second h (v-σ) := by
  funext x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  have he := congrArg (fun f : N → K × N => Hypersurface.secondForm S₃ model hG.toSmoothMetric f
    (fun y => normal model G (clock K N) (f y)) x u w) (leaf_points a ⟨v,W.sub hv⟩)
  exact he.trans (W.level_forms hG ht ⟨v,hv⟩ x u w).2

/-- The windows of times over which the leaves correspond. -/
theorem shifted (U : Set J) : Shifted h P (space hG ht) (identity_parametrization hG ht hn a) σ
    {r : J | r ∈ U ∧ r.val+σ ∈ A.carrier}
    {v : K | v.val ∈ A.carrier ∧ ∃ hr : v.val-σ ∈ J.carrier, (⟨_,hr⟩ : J) ∈ U} where
  into := by
    rintro v ⟨hv,hr,hU⟩
    exact ⟨⟨_,hr⟩,⟨hU,by rwa [sub_add_cancel]⟩,rfl⟩
  onto := by
    rintro r ⟨hr,hA⟩
    have he : r.val+σ-σ = r.val := add_sub_cancel_right _ _
    have hm : r.val+σ-σ ∈ J.carrier := he.symm ▸ r.property
    exact ⟨⟨_,W.sub hA⟩,⟨hA,hm,(Subtype.ext he : (⟨_,hm⟩ : J) = r).symm ▸ hr⟩,rfl⟩
  metric v hv := W.label_metric hG ht hn a P hv.1
  second v hv := W.label_second hG ht hn a P h hv.1

variable [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)]

include hn in
/-- An end atlas near `v-σ` gives an end atlas of the product near `v`. -/
theorem ends (H : ∀ s : J, ∃ U : J.toInterval.Window, s ∈ U.carrier ∧
      ∃ B : h.EndAtlas U.carrier, B.WeightedContinuous) {v : K} (hv : v.val ∈ A.carrier) :
    ∃ V : K.toInterval.Window, v ∈ V.carrier ∧
      ∃ B : (space hG ht).EndAtlas V.carrier, B.WeightedContinuous := by
  have hP : Parametrization I g J t F := Strategy.NormalGraph.parametrization W.product
  obtain ⟨U₀,hs,B,hB⟩ := H ⟨v.val-σ,W.shift _ hv⟩
  let U : Set J := {r : J | r ∈ U₀.carrier ∧ r.val+σ ∈ A.carrier}
  let V : Set K := {v : K | v.val ∈ A.carrier ∧ ∃ hr : v.val-σ ∈ J.carrier,
    (⟨_,hr⟩ : J) ∈ U₀.carrier}
  have hU : U.OrdConnected := U₀.connected.inter
    (A.connected.preimage_mono fun x y (h : x.val ≤ y.val) => add_le_add_left h σ)
  have hUn : U.Nonempty := ⟨⟨v.val-σ,W.shift _ hv⟩,hs,by
    change v.val-σ+σ ∈ A.carrier
    rwa [sub_add_cancel]⟩
  have hV : V.OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    have hA : z.val ∈ A.carrier := A.connected.out hx.1 hy.1 hz
    refine ⟨hA,W.shift _ hA,?_⟩
    obtain ⟨hx₁,hx₂⟩ := hx.2
    obtain ⟨hy₁,hy₂⟩ := hy.2
    exact U₀.connected.out hx₂ hy₂ ⟨sub_le_sub_right (show x.val ≤ z.val from hz.1) σ,
      sub_le_sub_right (show z.val ≤ y.val from hz.2) σ⟩
  have hVo : IsOpen V := by
    let j : {v : K | v.val ∈ A.carrier} → J := fun v => ⟨v.val.val-σ,W.shift _ v.property⟩
    have hj : Continuous j := ((continuous_subtype_val.comp continuous_subtype_val).sub
      continuous_const).subtype_mk _
    have he : V = Subtype.val '' (j ⁻¹' U₀.carrier) := by
      ext x
      exact ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2.choose_spec,rfl⟩,
        fun ⟨y,hy,he⟩ => he ▸ ⟨y.property,W.shift _ y.property,hy⟩⟩
    rw [he]
    exact W.isOpen.isOpenMap_subtype_val _ (U₀.isOpen.preimage hj)
  have hvV : v ∈ V := ⟨hv,W.shift _ hv,hs⟩
  have hsub : U ⊆ U₀.carrier := inter_subset_left
  have S := W.shifted hG ht hn v hP h U₀.carrier
  exact ⟨⟨V,⟨v,hvV⟩,hV,hVo⟩,hvV,S.atlas (B.restrict hsub hUn hU) hV,
    S.weighted hV (hB.restrict hsub hUn hU)⟩

end Curvature.Terminal.Collar.Window
