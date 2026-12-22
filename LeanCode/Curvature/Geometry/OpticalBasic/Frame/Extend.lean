import Curvature.Geometry.Optical
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local orthonormal extensions in the screen

For part (5) of `st:geometry:optical-basic`, extend a finite
orthonormal family on a single screen fibre. At every insertion
the residual agrees with the prescribed vector at the centre.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ScreenField

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [DecidableEq ι] {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M}

local notation "I" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

private theorem normalize {X : TangentField E M} (hX : s.IsVector X) (hp : p ∈ U)
    (hu : g p (X p) (X p) = 1) :
    ∃ (W : Set M) (ho : IsOpen W) (hw : W ⊆ U) (Y : TangentField E M),
      p ∈ W ∧ (s.restrict ho hw).IsVector Y ∧ Y p = X p ∧
      (∀ q ∈ W, g q (Y q) (Y q) = 1) ∧
      ∀ q ∈ W, ∀ v, g q v (X q) = 0 → g q v (Y q) = 0 := by
  let r := fun q => g q (X q) (X q)
  have hr : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ r U := smooth_pair hg s.isOpen hX.1 hX.1
  let W := U ∩ r ⁻¹' Ioi 0
  have ho : IsOpen W := hr.continuousOn.isOpen_inter_preimage s.isOpen isOpen_Ioi
  have hw : W ⊆ U := inter_subset_left
  have hp' : p ∈ W := ⟨hp,show 0 < r p from by simp [r,hu]⟩
  have hd : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun q => Real.sqrt (r q)) W := by
    intro q hq
    have hpos : 0 < r q := hq.2
    have h : ContDiffAt ℝ ∞ Real.sqrt (r q) := contDiffAt_id.sqrt hpos.ne'
    exact h.comp_contMDiffWithinAt (f := r) (hr.mono hw q hq)
  let c := fun q => (Real.sqrt (r q))⁻¹
  have hc : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ c W :=
    hd.inv₀ (fun q hq => (Real.sqrt_pos.mpr (show 0 < r q from hq.2)).ne')
  refine ⟨W,ho,hw,c • X,hp',⟨hc.smul_section (hX.1.mono hw),fun q hq =>
    (s.fibre q).plane.smul_mem (c q) (hX.2 q (hw hq))⟩,?_,?_,?_⟩
  · change c p • X p = _
    simp [c,r,hu]
  · intro q hq
    have hpos : 0 < r q := hq.2
    change g q (c q • X q) (c q • X q) = _
    rw [map_smul (g q),smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
    change c q * (c q * r q) = 1
    unfold c
    rw [← mul_assoc,← sq,inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  intro q hq v hv
  change g q v (c q • X q) = _
  rw [map_smul,hv,smul_zero]

theorem extend_ortho (hp : p ∈ U) (v : ι → (s.fibre p).plane)
    (hv : ∀ i j, g p (v i) (v j) = if i = j then 1 else 0) (t : Finset ι) :
    ∃ (W : Set M) (ho : IsOpen W) (hw : W ⊆ U) (X : ι → TangentField E M),
      p ∈ W ∧ (∀ i ∈ t, (s.restrict ho hw).IsVector (X i) ∧ X i p = v i) ∧
      ∀ q ∈ W, ∀ i ∈ t, ∀ j ∈ t, g q (X i q) (X j q) = if i = j then 1 else 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨U,s.isOpen,Subset.rfl,fun _ => 0,hp,by simp,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨A,ha,haU,X,hpa,hX,hXX⟩ := ih
    obtain ⟨B,hb,hbU,Y,hpb,hY,hy⟩ := s.local_extension hp (v i)
    let W := A ∩ B
    have ho := ha.inter hb
    have hw : W ⊆ U := inter_subset_left.trans haU
    let r := s.restrict ho hw
    let c := fun j q => g q (X j q) (Y q)
    let V : TangentField E M := fun q => Y q - ∑ j ∈ t, c j q • X j q
    have hV : r.IsVector V := by
      have hy' : SmoothOn Y W := hY.1.mono inter_subset_right
      constructor
      · apply hy'.sub_section
        apply ContMDiffOn.sum_section (t := fun j q => c j q • X j q)
        intro j hj
        have hx : SmoothOn (X j) W := (hX j hj).1.1.mono inter_subset_left
        exact (smooth_pair hg ho hx hy').smul_section hx
      intro q hq
      apply (s.fibre q).plane.sub_mem (hY.2 q hq.2)
      exact Submodule.sum_mem _ (fun j hj => (s.fibre q).plane.smul_mem _ ((hX j hj).1.2 q hq.1))
    have hVp : V p = v i := by
      have hc (j) (hj : j ∈ t) : c j p • X j p = 0 := by
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [c,(hX j hj).2,hy,hv,hji]
      unfold V
      rw [Finset.sum_eq_zero hc,sub_zero,hy]
    have hperp (q) (hq : q ∈ W) (j) (hj : j ∈ t) : g q (X j q) (V q) = 0 := by
      unfold V
      rw [map_sub,map_sum,Finset.sum_eq_single_of_mem j hj]
      · rw [map_smul,hXX q hq.1 j hj j hj,if_pos rfl,smul_eq_mul,mul_one]
        exact sub_self _
      intro k hk hkj
      rw [map_smul,hXX q hq.1 j hj k hk,if_neg (Ne.symm hkj),smul_zero]
    obtain ⟨D,hd,hdW,Z,hpd,hZ,hz,hu,hper⟩ :=
      r.normalize hV (p := p) ⟨hpa,hpb⟩ (by rw [hVp,hv,if_pos rfl])
    let F := fun j => if j = i then Z else X j
    have hF (j) (hj : j ∈ t) : F j = X j := if_neg fun e : j = i => hi (e ▸ hj)
    have hFi : F i = Z := if_pos rfl
    refine ⟨D,hd,hdW.trans hw,F,hpd,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hFi]
        exact ⟨hZ,hz.trans hVp⟩
      rw [hF j hj]
      exact ⟨⟨(hX j hj).1.1.mono (hdW.trans inter_subset_left),
        fun q hq => (hX j hj).1.2 q (hdW hq).1⟩,(hX j hj).2⟩
    intro q hq j hj k hk
    have he (l) (hl : l ∈ t) : g q (X l q) (Z q) = 0 :=
      hper q hq _ (hperp q (hdW hq) l hl)
    rcases Finset.mem_insert.mp hj with hji | hj'
    · subst j
      rcases Finset.mem_insert.mp hk with hki | hk'
      · subst k
        rw [hFi,hu q hq,if_pos rfl]
      have hne : i ≠ k := fun e => hi (e.symm ▸ hk')
      rw [hFi,hF k hk',hg.symm,he k hk',if_neg hne]
    rcases Finset.mem_insert.mp hk with hki | hk'
    · subst k
      have hne : j ≠ i := fun e => hi (e ▸ hj')
      rw [hF j hj',hFi,he j hj',if_neg hne]
    rw [hF j hj',hF k hk',hXX q (hdW hq).1 j hj' k hk']

end Curvature.Optical.ScreenField
