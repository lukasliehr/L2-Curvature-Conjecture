import Curvature.Introduction.Development.Cuts.Translate
import Curvature.Registration.Restart.Blocks
import Curvature.Registration.RestartData
import Curvature.Registration.LocalAgreement

/-!
# Restarting on a common labelled slice

For `st:P0-match:causal:restart`, retain the full future portion
of each development. A later common time, possibly excluded from
both intervals, suffices. Comparing the lapse and the spatial block
after translation avoids a second cut on the shifted manifolds.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf shiftedCharts shiftedManifold)
open TimeCut (restricted leafCharts leafManifold)
open Time.Forward (suffix suffix_subset suffix_least fromTime fromTime_segment)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (q : D.Forms)
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M']
    {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d' : Development q.data I' J' g' t' ι' F')

theorem restart_agreement (hd : d.Smooth) (had : d.Admissible)
    (hd' : d'.Smooth) (had' : d'.Admissible)
    (s : J) (s' : J') (hs : s.val = s'.val) {R : ℝ}
    (hr : s.val < R) (hj : Ico 0 R ⊆ J.carrier) (hj' : Ico 0 R ⊆ J'.carrier)
    (hg : d.product.metric s.val = d'.product.metric s'.val)
    (hk : d.product.second d.space s.val = d'.product.second d'.space s'.val)
    (hp : (d.datum s).P 1 < ⊤ ∨ (d'.datum s').P 1 < ⊤) :
    ∃ δ ∈ Ioo 0 (R-s.val), ∀ r ∈ Icc s.val (s.val+δ),
      d.product.metric r = d'.product.metric r ∧ ∀ x, d.product.rate x r = d'.product.rate x r := by
  obtain ⟨hP,hg',hk'⟩ := d.common_restart q d' s s' hg hk hp
  let a := (R-s.val)/2
  have ha : 0 < a := half_pos (sub_pos.mpr hr)
  have ht := half_lt_self (sub_pos.mpr hr)
  have hu : s.val+a ∈ Ico 0 R :=
    ⟨add_nonneg (J.nonneg s.property) ha.le,lt_sub_iff_add_lt'.mp ht⟩
  let b : J := ⟨s.val+a,hj hu⟩
  let b' : J' := ⟨s'.val+a,hj' (by rw [← hs]; exact hu)⟩
  have hsb : s < b := show s.val < s.val+a from lt_add_of_pos_right _ ha
  have hsb' : s' < b' := show s'.val < s'.val+a from lt_add_of_pos_right _ ha
  let K := suffix s b hsb
  let K' := suffix s' b' hsb'
  let hK := suffix_subset s b hsb
  let hK' := suffix_subset s' b' hsb'
  let h₀ := suffix_least s b hsb
  let h₀' := suffix_least s' b' hsb'
  let L := fromTime s b hsb
  let L' := fromTime s' b' hsb'
  let C := TimeCut.restrict d.space (K := K) hK
  let C' := TimeCut.restrict d'.space (K := K') hK'
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
  letI := shiftedCharts (t := restricted t K) h₀
  letI := shiftedManifold (t := restricted t K) h₀
  letI := C'.charts
  letI := C'.manifold
  letI := leafCharts (t := t') (K := K') (J := J'.toDomain) hK'
  letI := leafManifold (t := t') (K := K') (J := J'.toDomain) hK'
  letI := shiftedCharts (t := restricted t' K') h₀'
  letI := shiftedManifold (t := restricted t' K') h₀'
  obtain ⟨i,G,p,hp₁,_,_,hG,_,hap⟩ :=
    d.shift (D' := d.restartData s) hd K hK (s := s) h₀ (d.slice s)
      (d.restart_metric s) (d.restart_second s)
  obtain ⟨i',G',p',hp₂,_,_,hG',_,hap'⟩ :=
    d'.shift (D' := d.restartData s) hd' K' hK' (s := s') h₀' (d'.slice s') hg' hk'
  have hL : Icc 0 a ⊆ L.carrier := by
    simpa only [b,add_sub_cancel_left] using fromTime_segment s b hsb
  have hL' : Icc 0 a ⊆ L'.carrier := by
    simpa only [b',add_sub_cancel_left] using fromTime_segment s' b' hsb'
  obtain ⟨δ,hδ,he⟩ := local_agreement p p' hp₁ (hap had) hp₂ (hap' had') ha hL hL' hP
  have hF (τ : L) (x : D.M) : (G (τ.val,x)).val = F (s.val + τ.val,x) := by
    exact (hG τ x).trans (congrArg (fun y => F (s.val + τ.val,y)) ((d.slice s).symm_apply_apply x))
  have hF' (τ : L') (x : D.M) : (G' (τ.val,x)).val = F' (s'.val + τ.val,x) := by
    exact (hG' τ x).trans (congrArg (fun y => F' (s'.val + τ.val,y)) ((d'.slice s').symm_apply_apply x))
  have h₁ := d.product.shifted_blocks d.space C hK (G := G) (s := s.val)
    (L := L.toDomain) hF p.product
  have h₂ := d'.product.shifted_blocks d'.space C' hK' (G := G') (s := s'.val)
    (L := L'.toDomain) hF' p'.product
  refine ⟨δ,⟨hδ.1,hδ.2.trans ht⟩,fun r h => ?_⟩
  have huδ : r-s.val ∈ Icc 0 δ := ⟨sub_nonneg.mpr h.1,sub_le_iff_le_add'.mpr h.2⟩
  have hua := Icc_subset_Icc_right hδ.2.le huδ
  obtain ⟨hg₁,hn₁⟩ := h₁ ⟨_,hL hua⟩
  obtain ⟨hg₂,hn₂⟩ := h₂ ⟨_,hL' hua⟩
  obtain ⟨he₁,he₂⟩ := he _ huδ
  have er : s'.val + (r-s.val) = r := by rw [← hs,add_sub_cancel]
  dsimp only at hg₁ hn₁ hg₂ hn₂
  rw [add_sub_cancel] at hg₁ hn₁
  rw [er] at hg₂ hn₂
  exact ⟨hg₁.symm.trans (he₁.trans hg₂),fun x => (hn₁ x).symm.trans ((he₂ x).trans (hn₂ x))⟩

end Curvature.Development
