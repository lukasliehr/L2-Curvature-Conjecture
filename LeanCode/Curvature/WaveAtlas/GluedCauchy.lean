import Curvature.WaveAtlas.GluedCauchy.Length
import Curvature.WaveAtlas.GluedCauchy.Limits
import Curvature.Geometry.Temporal.Basic

/-!
# Cauchy levels for a closed product with bounded causal speed

Lemma 132.10. Only the spatial projection of the closed product
needs a derivative. In particular it suffices to have a closed
embedding into the real clock times the complete label manifold.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Causal
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {g₀ : BilinearField S Y}
    {c V : ℝ} {a b : ℝ} {D : Time.Domain} {γ : ℝ → M}
    {t : M → ℝ} {x : M → Y}
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

open Topology
variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [T2Space Y]

theorem glued_cauchy (hg : IsRiemannian S g₀) (hc : hg.LengthComplete)
    (hp : IsClosedEmbedding (fun p => (t p,x p))) (hx : ContMDiff I S 1 x)
    (hb : SpeedBound I g t g₀ x V) (hm : SmoothMetric I g)
    (ht : ContMDiff I R 1 t) (hn : ∀ p, clockSquare I g t p < 0)
    (hr : ∀ p, t p ∈ Icc 0 c) {B : Set M} (hend : ∀ p ∈ B, t p = 0 ∨ t p = c)
    {s : ℝ} (hs : s ∈ Icc 0 c) :
    Cauchy I g (normal I g t) B t s := by
  apply Cauchy.of_future
  intro D γ hcurve hi
  obtain ⟨J,e,δ,_,_,he,hδ,ht',_,_,h⟩ := hcurve.causal_clock hm ht hn
  have hsub : J.carrier ⊆ Icc 0 c := by
    intro u hu
    exact ht' u hu ▸ hr (δ u)
  have hall := full_range hg hc hp ht' (hδ.distance_bound hg hx ht hb ht')
    ((h B).mpr hi) hsub hend
  let v : J := ⟨s,hall.symm ▸ hs⟩
  refine ⟨e.symm v,(he _).1.symm.trans (congrArg Subtype.val (e.apply_symm_apply v)),?_⟩
  intro u hu
  apply e.injective
  rw [e.apply_symm_apply]
  exact Subtype.ext ((he u).1.trans hu)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [T2Space Y] [IsManifold S ∞ Y]
    [ChartedSpace X Y] [ChartedSpace H M] in
theorem closed_product (P : Icc (0:ℝ) c × Y ≃ₜ M) (he : ∀ z, t (P z) = z.1.val) :
    IsClosedEmbedding (fun p => (t p,(P.symm p).2)) := by
  have h := (isClosed_Icc.isClosedEmbedding_subtypeVal.prodMap
    (IsClosedEmbedding.id (X := Y))).comp P.symm.isClosedEmbedding
  have hf : (fun p => (t p,(P.symm p).2)) =
      Prod.map (Subtype.val : Icc (0:ℝ) c → ℝ) (id : Y → Y) ∘ P.symm := by
    funext p
    have hh := he (P.symm p)
    rw [P.apply_symm_apply] at hh
    exact Prod.ext hh rfl
  rwa [hf]

variable {J : Time.Domain} [∀ s : J, ChartedSpace X (Temporal.Leaf J t s)]

theorem closed_levels (h : Temporal.Space I g J t) (hJ : J.carrier = Icc 0 c)
    (hg : IsRiemannian S g₀) (hc : hg.LengthComplete)
    (P : Icc (0:ℝ) c × Y ≃ₜ M) (he : ∀ z, t (P z) = z.1.val)
    (hx : ContMDiff I S 1 (fun p => (P.symm p).2))
    (hb : SpeedBound I g t g₀ (fun p => (P.symm p).2) V) (s : J) :
    Cauchy I g (normal I g t) (I.boundary M) t s.val := by
  have hr (p : M) : t p ∈ Icc 0 c := hJ ▸ h.slab.values p
  refine glued_cauchy hg hc (closed_product P he) hx hb h.slab.metric.toSmoothMetric
    h.slab.clock h.slab.timelike hr ?_ (hJ ▸ s.property)
  intro p hp
  have hu := (h.slab.boundary p).mp hp
  rw [hJ,interior_Icc] at hu
  exact or_iff_not_imp_left.mpr fun h₀ =>
    le_antisymm hu.1.2 (le_of_not_gt fun h' => hu.2 ⟨lt_of_le_of_ne hu.1.1 (Ne.symm h₀),h'⟩)

end Curvature.Causal
