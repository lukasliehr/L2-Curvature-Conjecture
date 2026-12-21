import Curvature.WaveAtlas.Restricted.Comparison

/-!
# Restriction without loss in the full higher bounds

For `st:fd203-3:restricted` retain the global Euclidean coordinates
on the restricted end. On a translated ball the spatial derivative
of the matrix is itself a translated Euclidean array.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (exterior unweightedNorm weightedNorm)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R H Λ M : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {c d : OpenPartialHomeomorph Y X}

theorem core_target (L : Layout Y r R N) (i : Fin N) :
    (L.φ i).target = (Weighted.ball (2*r) : Set X) :=
  (L.core_target _).trans (ball_eq _).symm

theorem translate_zero {U V : Weighted.Region} {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {f g : X → Z}
    (hf : ContDiffOn ℝ ∞ f V) (hs : (U : Set X) ⊆ V) (he : EqOn g f U) (j : ℕ) :
    unweightedNorm U j g ≤ unweightedNorm V j f :=
  Spatial.translate (p := 0) hf (fun x hx => by simpa only [add_zero] using hs hx)
    (fun x hx => by rw [he hx,add_zero]) j

variable [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] {A : Type*} {B : ℕ → ℝ}
    (P : Input L A Λ M B) (α : A)

namespace Input

theorem regular_array {V : Weighted.Region} (h : c ∈ maximalAtlas S ∞ Y)
    (ht : c.target = (V : Set X)) :
    ContDiffOn ℝ ∞ (deviation c (P.g α)) V ∧
    ContDiffOn ℝ ∞ (array c (P.k α)) V ∧
    ContDiffOn ℝ ∞ (derivative c (P.g α)) V := by
  rw [← ht]
  exact ⟨deviation_smooth h (P.metric_smooth α),array_smooth h (P.regular α),
    derivative_smooth h (P.metric_smooth α)⟩

theorem higher_restrict {U V : Weighted.Region} (h : Restriction c d)
    (hu : c.target = (U : Set X)) (hv : d.target = (V : Set X)) (j : ℕ) :
    higherSize U c (P.g α) (P.k α) j ≤ higherSize V d (P.g α) (P.k α) j := by
  have hs : (U : Set X) ⊆ V := by
    rw [← hu,← hv]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := c.surjOn hx
    rw [h.same hy]
    exact d.map_source (h.inside hy)
  obtain ⟨_,hk,hg⟩ := P.regular_array α h.larger hv
  exact add_le_add (translate_zero hg hs (fun _ hx => h.gradients _ (hu.symm.le hx)) j)
    (translate_zero hk hs (fun _ hx => h.values _ (hu.symm.le hx)) j)

theorem higher_ball (p : Center r R) (j : ℕ) :
    higherSize (Weighted.ball (2*r)) (L.translated p) (P.g α) (P.k α) j ≤
      higherSize (exterior R) L.Φ (P.g α) (P.k α) j := by
  obtain ⟨_,hk,hg⟩ := P.regular_array α L.end_atlas L.end_target
  exact higher_translate (p := p.val) _ _ hg hk
    (fun x hx => L.end_target.le (L.shifted p x ((ball_eq _).le hx)))
    (fun _ hx => L.translated_derivative p ((ball_eq _).le hx) _)
    (fun _ hx => L.translated_array p ((ball_eq _).le hx) _) j

variable (h : Enlargement L E)
include h

theorem higher_core (i : Fin N₁) (j : ℕ) :
    higherSize (Weighted.ball (2*r)) (E.φ i) (P.g α) (P.k α) j ≤ ENNReal.ofReal (B j) := by
  obtain ⟨l,hl⟩ := h.core_restriction i
  have he := P.higher_restrict α hl (core_target E i)
    ((L.chart_target l).trans (ball_eq _).symm) j
  refine he.trans ?_
  cases l with
  | inl l => exact P.core_orders α l j
  | inr p => exact (P.higher_ball α p j).trans (P.end_orders α j)

theorem higher_end (j : ℕ) :
    higherSize (exterior H) E.Φ (P.g α) (P.k α) j ≤ ENNReal.ofReal (B j) :=
  (P.higher_restrict α h.end_restriction E.end_target L.end_target j).trans (P.end_orders α j)

theorem mixed_end : E.mixedSize (P.g α) (P.k α) ≤ ENNReal.ofReal M := by
  have hs : (exterior H : Set X) ⊆ exterior R := fun _ hx =>
    (show R < H by linarith [h.large]).trans hx
  obtain ⟨hg,hk,_⟩ := P.regular_array α L.end_atlas L.end_target
  have hm := P.higher_restrict α h.end_restriction E.end_target L.end_target 2
  have he : EqOn (deviation E.Φ (P.g α)) (deviation L.Φ (P.g α)) (exterior H) :=
    fun _ hx => h.end_restriction.differences _ (E.end_target.symm.le hx)
  have he' : EqOn (array E.Φ (P.k α)) (array L.Φ (P.k α)) (exterior H) :=
    fun _ hx => h.end_restriction.values _ (E.end_target.symm.le hx)
  refine le_trans ?_ (P.mixed α).exterior
  simp only [Layout.mixedSize,add_assoc (_ + _) _ _]
  exact add_le_add (add_le_add (Spatial.translate_weighted hg hs he _ _)
    (Spatial.translate_weighted hk hs he' _ _)) hm

end Input
end Curvature.WaveAtlas
