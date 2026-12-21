import Curvature.Graph.Ordered.Uniform
import Curvature.Graph.Ordered.Clock.Evaluation
import Curvature.Graph.SmoothMap

/-!
# The rectangle for every member of the family

The choice of the shifted inverse controls both the contraction
and the sign at the initial graph in Theorem 28.15. Evaluation
uses the unique continuous representative of the same inverse.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered
open Weighted.Elliptic (JacobiData)
open Weighted.Elliptic.JacobiData (potential)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open SmoothMap (rep)
open Rectangle (pair)
local notation "I" => 𝓘(ℝ,X)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
-- Use the same submodule instances throughout the graph construction.
namespace Banach

variable {g : BilinearField I Y} {hg : IsRiemannian I g}
    (W : Weighted.Elliptic.AtlasData hg) (D : Weighted.Elliptic.CoreAtlas Y) (δ : ℝ)

scoped instance targetNorm : NormedAddCommGroup (W.Y δ) := inferInstance
scoped instance targetSpace : NormedSpace ℝ (W.Y δ) := inferInstance
scoped instance targetComplete : CompleteSpace (W.Y δ) := W.y_complete δ
scoped instance sourceNorm : NormedAddCommGroup (D.XSpace δ) := inferInstance
scoped instance sourceSpace : NormedSpace ℝ (D.XSpace δ) := inferInstance

end Banach
open scoped Banach


variable {A : Type u} {P : Input L A Λ M B}
    (p : Parameters Z) (O : Output Z P) (α : A)

abbrev field (d : p.D.Member (P.metric α) (P.k α)) :=
  SmoothMap.F O α p.D p.he p.hr p.range p.shift_pos d (Z.atlas P α).1

structure Solution (p : Parameters Z) (O : Output Z P) (α : A) where
  d : p.D.Member (P.metric α) (P.k α)
  J : p.D.core.XSpace p.σ ≃L[ℝ] d.atlas.Y p.σ
  V : d.atlas.Y p.σ
  initial : Rectangle.Dx (field p O α d) 0 0 1 = V
  margin : ∀ x, p.cJ ≤ 1 + evaluation Z p.D p.range d x (-J.symm V)
  data : Rectangle.Data (T Z/4) p.ρ₁ (p.C.{u,v} B) (field p O α d) J

theorem smooth (d : p.D.Member (P.metric α) (P.k α)) :
    ContDiffOn ℝ ∞ (field p O α d) (Rectangle.openSet _ (T Z/4) p.ρ₁) :=
  (SmoothMap.smooth O α p.D p.he p.hr p.range p.shift_pos d (Z.atlas P α).1).mono
    (sub Z p.D p.range _)

private theorem make_data {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b C K M₁ M₂ : ℝ} {U : Set (Rectangle.Domain E)}
    (F : Rectangle.Domain E → V) (J : E ≃L[ℝ] V)
    (ht : 0 < a) (hr : 0 < b) (hK : 1 ≤ K) (hk : K ≤ C)
    (h₁ : M₁ ≤ C) (h₂ : M₂ ≤ C) (hs : Rectangle.openSet E a b ⊆ U) (hu : 0 ∈ U)
    (hf : ContDiffOn ℝ ∞ F U) (hz : F 0 = 0)
    (hi : Rectangle.Dy F 0 0 = J.toContinuousLinearMap)
    (hb : ∀ y, ‖J.symm y‖ ≤ K * ‖y‖)
    (hbound : ∀ {z}, z ∈ U → ‖fderiv ℝ F z‖ ≤ M₁)
    (hlip : ∀ {z w}, z ∈ U → w ∈ U → ‖fderiv ℝ F z - fderiv ℝ F w‖ ≤ M₂ * ‖z-w‖) :
    Rectangle.Data a b C F J := by
  refine ⟨ht,hr,hK.trans hk,(hf.mono hs).differentiableOn (by simp),hz,hi,
    (J.symm.toContinuousLinearMap.opNorm_le_bound (zero_le_one.trans hK) hb).trans hk,
    fun _ h => (hbound (hs h)).trans h₁,?_⟩
  intro z h
  have hh := hlip (hs h) hu
  rw [sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

private theorem data_of_inverse
    (D : JacobiData Y) (he : D.endChart = Z.E.Φ) (hr : D.core.R₀ = Z.params.R)
    {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0) (hs : -1/2 < δ) (d : D.Member (P.metric α) (P.k α))
    (hc : Z.E.Controlled (P.g α) Z.params.Λ) (J : D.core.XSpace δ ≃L[ℝ] d.atlas.Y δ)
    (hi : Rectangle.Dy (SmoothMap.F O α D he hr hd hs d hc) 0 0 = J.toContinuousLinearMap)
    {C K : ℝ} (ho : 1 ≤ K) (hk : K ≤ C)
    (h₁ : SmoothMap.M₁.{u,v} Z B D hd ≤ C) (h₂ : SmoothMap.M₂.{u,v} Z B D hd ≤ C)
    (hbound : ∀ y, ‖J.symm y‖ ≤ K * ‖y‖) :
    Rectangle.Data (T Z/4) (radius Z D hd (SmoothMap.ρ Z D hd)) C
      (SmoothMap.F O α D he hr hd hs d hc) J :=
  make_data (E := D.core.XSpace δ) (V := d.atlas.Y δ) (U := SmoothMap.U Z D hd)
    (SmoothMap.F O α D he hr hd hs d hc) J
    (div_pos (T_pos Z) (by norm_num)) (radius_pos Z D hd (SmoothMap.ρ_pos D hd Z))
    ho hk h₁ h₂ (sub Z D hd _) (SmoothMap.zero_mem D hd Z)
    (SmoothMap.smooth O α D he hr hd hs d hc) (SmoothMap.zero O α D he hr hd hs d hc)
    hi hbound (SmoothMap.fderiv_bound O α D he hr hd hs d hc)
    (SmoothMap.fderiv_lipschitz O α D he hr hd hs d hc)

private theorem margin_of_inverse (d : p.D.Member (P.metric α) (P.k α))
    (w : p.D.core.XSpace p.σ) (v : Y → ℝ) (hv : Continuous v)
    (he : v =ᵐ[Harmonic.volumeMeasure (P.metric α)] p.D.core.reprX w)
    (hc : ∀ x, p.cJ ≤ 1 - v x) :
    ∀ x, p.cJ ≤ 1 + evaluation Z p.D p.range d x (-w) := by
  have eq : v = rep p.D p.range d w :=
    Weighted.Elliptic.CoreAtlas.continuous_unique hv
      (SmoothMap.rep_smooth p.D p.range d w).continuous
      (he.trans (SmoothMap.rep_ae p.D p.range d w).symm)
  intro x
  rw [map_neg,evaluation_apply,← eq,← sub_eq_add_neg]
  exact hc x

theorem solution (d : p.D.Member (P.metric α) (P.k α)) : Nonempty (Solution p O α) := by
  obtain ⟨_,_,J,hJ,hbound,V,hV,v,⟨hv,he,hc⟩,_⟩ := p.inverse d
  let L : p.D.core.XSpace p.σ ≃L[ℝ] d.atlas.Y p.σ := J
  obtain ⟨hi,hf⟩ := SmoothMap.initial_parts O α p.D p.he p.hr p.range p.shift_pos d
    (Z.atlas P α).1 L hJ V hV
  exact ⟨⟨d,L,V,hf,margin_of_inverse p α d (L.symm V) v hv he hc,
    data_of_inverse O α p.D p.he p.hr p.range p.shift_pos d (Z.atlas P α).1 L hi p.one
      (p.bounds.{u,v} B).1 (p.bounds.{u,v} B).2.2.1 (p.bounds.{u,v} B).2.2.2 hbound⟩⟩

namespace Solution
variable {p O α} (s : Solution p O α)

theorem regular : ContDiffOn ℝ ∞ (field p O α s.d) (Rectangle.openSet _ (T Z/4) p.ρ₁) :=
  smooth p O α s.d

theorem speed : ∀ t, |t| < p.width.{u,v} B →
    ∀ x, p.cJ/2 ≤ 1 + rep p.D p.range s.d (deriv s.data.branch t) x :=
  fun _ ht => s.data.ordered s.regular p.margin.1 s.initial (evaluation Z p.D p.range s.d)
    (fun x => (evaluation_bound Z p.D p.range s.d x).trans (p.bounds.{u,v} B).2.1) s.margin ht

end Solution
end Curvature.Graph.Ordered
