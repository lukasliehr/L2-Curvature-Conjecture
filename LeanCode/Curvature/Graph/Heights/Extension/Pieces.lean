import Curvature.Graph.Heights.Extension.Weights
import Curvature.Graph.Heights.Extension.Overlap
import Curvature.Graph.Heights.Basic
import Curvature.Graph.SmoothMap.Labels.Representative

/-!
# From a label chart to the defining partition

Intersect the closed cutoff support with the compact height support
before applying the smooth transition map. The overlap and all of
its constants are fixed independently of the height.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData CoreAtlas)
open Weighted (LocalSobolev Region vol)
open Labels (Index label working read)
open SmoothMap (rep rep_ae rep_smooth read_contDiff)
open Harmonic (volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N}
    {S : Selection p E} {i : Index S} (P : Ball S i)
    {Λ δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open Weighted.Elliptic (transition)
open Compact (compact_squares overlap)

variable {K : Set X} (A : CoreAtlas Y)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem piece_control (hk : IsCompact K) (hs : K ⊆ P.O) (δ : ℝ) (q : A.Index) :
    ∃ B C : ℝ≥0∞, B < ⊤ ∧ C < ⊤ ∧ ∀ {w : X → ℝ},
      let f := (P.O : Set X).indicator w
      let z := A.scalarPiece (P.extend w) q
      LocalSobolev ⊤ 2 f → weakSize ⊤ 4 f univ < ⊤ → (∀ x ∈ P.O, x ∉ K → w x = 0) →
      LocalSobolev ⊤ 2 z ∧ A.pieceSq 2 δ q z ≤ B * weakSize ⊤ 4 f univ ^ 2 ∧
        eLpNorm (Weighted.hessian ⊤ z) 4 volume ≤ C * weakSize ⊤ 4 f univ := by
  let c := A.chart q
  let T := c.symm.trans (label S i)
  let η := A.ζ q ∘ c.symm
  let F := tsupport (A.ζ q) ∩ (label S i).symm '' K
  have hh := hs.trans P.subset_target
  have hm : IsCompact F := (hk.image_of_continuousOn
    ((label S i).continuousOn_symm.mono hh)).inter_left (isClosed_tsupport _)
  have hc : F ⊆ c.source := inter_subset_left.trans (A.support_source q)
  have hF := hm.image_of_continuousOn (c.continuousOn.mono hc)
  have ht : c '' F ⊆ T.source := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨c.map_source (hc hy),?_⟩
    change c.symm (c y) ∈ (label S i).source
    rw [c.left_inv (hc hy)]
    obtain ⟨x,hx,rfl⟩ := hy.2
    exact (label S i).map_target (hh hx)
  have hi : ContDiffOn ℝ 1 T.symm T.target :=
    (transition (Labels.label_atlas S i) (A.atlas q)).of_le (by simp)
  have hη : ContDiffOn ℝ ∞ η T.source := (A.cutoff_smooth q).mono inter_subset_left
  obtain ⟨B,hB,hb⟩ := overlap hF ht (transition (A.atlas q) (Labels.label_atlas S i)) hi hη
  obtain ⟨C,hC,hc'⟩ := compact_squares hF δ
  refine ⟨C * B ^ 2,9 * B,by finiteness,by finiteness,fun {w} hf hn hz => ?_⟩
  let f := (P.O : Set X).indicator w
  let z := A.scalarPiece (P.extend w) q
  have ho : ∀ x ∉ c '' F, z x = 0 := by
    intro x hx
    by_cases h : x ∈ c.target
    · change A.scalarPiece _ q x = 0
      rw [A.scalarPiece_on q _ h]
      by_contra hn
      have hy : c.symm x ∈ tsupport (A.ζ q) :=
        subset_tsupport _ ((mul_ne_zero_iff.mp hn).1)
      have hu := P.extend_supported hz ((mul_ne_zero_iff.mp hn).2)
      exact hx ⟨_,⟨hy,hu⟩,c.right_inv h⟩
    · exact indicator_of_notMem h (fun u => η u • P.extend w (c.symm u))
  have he (x : X) (hx : x ∈ T.source) : z x = η x * f (T x) := by
    have hu : c.symm x ∈ (label S i).source := hx.2
    rw [show z x = _ from A.scalarPiece_on q (P.extend w) hx.1]
    refine congrArg (η x * ·) ?_
    by_cases hv : T x ∈ P.O
    · exact (P.extend_on w (y := c.symm x) ⟨hu,hv⟩).trans (indicator_of_mem hv w).symm
    · exact (P.extend_off w (y := c.symm x) (fun hy => hv hy.2)).trans (indicator_of_notMem hv w).symm
  obtain ⟨hl,hd'⟩ := hb hf hn he ho
  refine ⟨hl,?_,?_⟩
  · have hq : A.pieceSq 2 δ q z ≤ C * weakSize ⊤ 4 z univ ^ 2 := by
      have h := hc' hl ho
      generalize q = q'
      cases q' with
      | inl => exact h.2
      | inr => exact h.1
    refine hq.trans ((mul_le_mul_right (pow_le_pow_left₀ zero_le hd' 2) _).trans_eq ?_)
    rw [mul_pow,mul_assoc]
  · have hl' := Labels.Compact.hessian_four hl
    rw [Weighted.vol_top,Opens.coe_top] at hl'
    exact hl'.trans ((mul_le_mul_right hd' _).trans_eq (mul_assoc ..).symm)

end Curvature.Graph.Heights.Ball
