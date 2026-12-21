import Curvature.Graph.Heights.Extension.Pieces

/-!
# Global extension of compactly supported heights

For `st:fd030-3:heights`, both terms of the mixed norm use the
same partition. Pointwise equality of the continuous representative
holds on and off the patch, including its boundary.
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


variable {K : Set X}

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold I ∞ Y] [ConnectedSpace Y]
    [SecondCountableTopology Y] in
theorem extend_continuous (hk : IsCompact K) (hs : K ⊆ P.O) {w : X → ℝ}
    (hw : ContinuousOn w P.O) (hz : ∀ x ∈ P.O, x ∉ K → w x = 0) :
    Continuous (P.extend w) := by
  let c := label S i
  have hm : IsCompact (c.symm '' K) :=
    hk.image_of_continuousOn (c.continuousOn_symm.mono (hs.trans P.subset_target))
  have hi : ContinuousOn (P.extend w) P.patch :=
    (hw.comp (c.continuousOn.mono P.patch_source) (fun _ hx => hx.2)).congr
      (fun _ hx => P.extend_on w hx)
  have ho : ContinuousOn (P.extend w) (c.symm '' K)ᶜ := by
    refine (continuousOn_const (c := (0:ℝ))).congr ?_
    intro y hy
    exact not_ne_iff.mp (fun h => hy (P.extend_supported hz h))
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ c.symm '' K
  · obtain ⟨x,hx,rfl⟩ := hy
    exact hi.continuousAt (P.patch_open.mem_nhds (P.symm_mem (hs hx)))
  · exact ho.continuousAt (hm.isClosed.isOpen_compl.mem_nhds hy)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem global_control (A : CoreAtlas Y) (hk : IsCompact K) (hs : K ⊆ P.O) (δ : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {w : X → ℝ},
      let f := (P.O : Set X).indicator w
      LocalSobolev ⊤ 2 f → weakSize ⊤ 4 f univ < ⊤ → (∀ x ∈ P.O, x ∉ K → w x = 0) →
      A.MemX δ (P.extend w) ∧ A.xNorm δ (P.extend w) ≤ B * weakSize ⊤ 4 f univ := by
  choose B C hB hC h using P.piece_control A hk hs δ
  let L := (∑ q, B q) ^ (1 / 2 : ℝ)
  have hl : L < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.sum_lt_top.mpr (fun _ _ => hB _)).ne
  have hc' : (∑ q, C q) < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ => hC _
  refine ⟨L + ∑ q, C q,ENNReal.add_lt_top.mpr ⟨hl,hc'⟩,fun {w} hf hn hz => ?_⟩
  let z := P.extend w
  let N := weakSize ⊤ 4 ((P.O : Set X).indicator w) univ
  have hh (q) := h q hf hn hz
  have hu : A.scalarNorm 2 δ z ≤ L * N := by
    apply Weighted.le_of_sq_eNorm
    rw [CoreAtlas.scalarNorm,A.partitionNorm_sq,mul_pow,show L ^ 2 = ∑ q, B q by
      unfold L; rw [one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero],
      Finset.sum_mul]
    exact Finset.sum_le_sum fun q _ => (hh q).2.1
  have hv : A.fourth z ≤ (∑ q, C q) * N := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun q _ => (hh q).2.2
  rw [add_mul]
  exact ⟨⟨⟨A.local_of_pieces le_rfl (fun q => (hh q).1),
    hu.trans_lt (ENNReal.mul_lt_top hl hn)⟩,hv.trans_lt (ENNReal.mul_lt_top hc' hn)⟩,add_le_add hu hv⟩

theorem extend_X (hk : IsCompact K) (hs : K ⊆ P.O) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {w : X → ℝ} {H : X → Hess},
      ContDiffOn ℝ 1 w P.O → WeakTwo P.O 4 w (fderiv ℝ w) H →
      (∀ x ∈ P.O, x ∉ K → w x = 0) →
      ∃ z : D.core.XSpace δ, rep D hd d z = P.extend w ∧
        ‖z‖ₑ ≤ C * P.Wsize w (fderiv ℝ w) H := by
  obtain ⟨B,hB,h⟩ := P.global_control D.core hk hs δ
  refine ⟨B * (∑ _ : Weighted.JetIndex 2, (1:ℝ≥0∞)),ENNReal.mul_lt_top hB
    (ENNReal.sum_lt_top.mpr fun _ _ => by norm_num),fun {w H} hw ht hz => ?_⟩
  obtain ⟨hf,hn,hN⟩ := Compact.global ht hk hs hz
  obtain ⟨hm,hb⟩ := h hf hn hz
  obtain ⟨z,he⟩ := (D.core.exists_reprX hg).mp hm
  refine ⟨z,CoreAtlas.continuous_unique (rep_smooth D hd d z).continuous
    (P.extend_continuous hk hs hw.continuousOn hz) ((rep_ae D hd d z).trans he),?_⟩
  rw [D.core.xNorm_eq_of_ae hg z he,mul_assoc]
  exact hb.trans (mul_le_mul_right hN _)

end Curvature.Graph.Heights.Ball
