import Curvature.Harmonic.CompactBalls
import Curvature.Harmonic.Restriction

/-!
# Lifting a straight segment in a controlled chart

The lower inclusion in `sc:harmonic:chart-ball`. For a fixed endpoint
strictly inside the proposed Euclidean ball, the whole lifted segment
remains in a single smaller compact ball. Continuous induction on the
parameter avoids selecting a sequence at a first exit.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic
open Atlas

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X}
    {Q r : ℝ} (hg : IsRiemannian I g)

theorem lifted_segment (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 ≤ Q)
    (hu : ∀ y ∈ χ.target, ∀ v, coefficients χ g y v v ≤ Q * ‖v‖ ^ 2)
    (x v : X) (hseg : ∀ t ∈ Icc (0:ℝ) 1, x + t • v ∈ χ.target) :
    hg.edist (χ.symm x) (χ.symm (x+v)) ≤ ENNReal.ofReal (Real.sqrt Q * ‖v‖) := by
  let L : ℝ → X := fun t => x + t • v
  let γ := χ.symm ∘ L
  have hc : ContDiff ℝ 1 L := by unfold L; fun_prop
  have hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).of_le (by simp)).comp
      hc.contMDiff.contMDiffOn hseg
  have hs (t) (ht : t ∈ Icc (0:ℝ) 1) : hg.speed γ t ≤ Real.sqrt Q * ‖v‖ := by
    have hl : HasDerivAt L v t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add x
    have hh := (contMDiffAt_symm_of_mem_maximalAtlas hχ (hseg t ht)).mdifferentiableAt (by simp)
    have hd : mfderiv 𝓘(ℝ) I γ t 1 = mfderiv I I χ.symm (L t) v := by
      unfold γ
      erw [mfderiv_comp (f := L) t hh hl.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        ContinuousLinearMap.comp_apply, hl.hasFDerivAt.fderiv]
      exact congrArg (mfderiv I I χ.symm (L t)) (show (ContinuousLinearMap.toSpanSingleton ℝ v) 1 = v by simp)
    rw [hg.speed_eq, hd]
    have h := Real.sqrt_le_sqrt (hu (L t) (hseg t ht) v)
    rw [Real.sqrt_mul hq, Real.sqrt_sq (norm_nonneg v)] at h
    exact h
  have he := hg.edist_le_elength zero_le_one hγ
  rw [show γ 0 = χ.symm x by simp [γ,L], show γ 1 = χ.symm (x + v) by simp [γ,L],
    hg.elength_of_integrable (hg.integrableOn_speed zero_le_one hγ)] at he
  refine he.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (setIntegral_mono_on (hg.integrableOn_speed zero_le_one hγ)
    (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc hs).trans_eq ?_
  simp [Real.volume_real_Icc]

theorem lower_inclusion [T2Space M] (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q)
    (hr : 0 < r) (hs : χ.source = hg.spatialBall p r) (hp : χ p = 0)
    (hu : ∀ y ∈ χ.target, ∀ v, coefficients χ g y v v ≤ Q * ‖v‖ ^ 2)
    (hk : IsCompact (closedBall hg p r)) : ball (0 : X) (r / Real.sqrt Q) ⊆ χ.target := by
  intro y hy
  rw [mem_ball, dist_zero_right, lt_div_iff₀ (Real.sqrt_pos.mpr hq), mul_comm] at hy
  let R := Real.sqrt Q * ‖y‖
  have hR : 0 ≤ R := by unfold R; positivity
  let K := closedBall hg p R
  have hK : IsCompact K := hk.of_isClosed_subset (closedBall_closed hg p R)
    (fun z hz => ⟨hr.le,hz.2.trans (ENNReal.ofReal_le_ofReal hy.le)⟩)
  have hsub : K ⊆ χ.source := by
    rw [hs]
    exact fun z hz => hz.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR).mpr hy)
  have hpK : p ∈ K := by
    letI := hg.emetric
    exact ⟨hR, show EDist.edist p p ≤ _ by simp⟩
  have him : χ '' K ⊆ χ.target := image_subset_iff.mpr (fun z hz => χ.map_source (hsub hz))
  let S := (fun t : ℝ => t • y) ⁻¹' (χ '' K)
  have hcl : IsClosed S := (hK.image_of_continuousOn (χ.continuousOn.mono hsub)).isClosed.preimage
    (continuous_id.smul continuous_const)
  have h₀ : (0:ℝ) ∈ S := ⟨p,hpK,by simpa using hp⟩
  have hall : Icc (0:ℝ) 1 ⊆ S := by
    apply (hcl.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h₀
    intro t ht hleft
    have hty : t • y ∈ χ.target := him (hleft (right_mem_Icc.mpr ht.1))
    have hc : Continuous (fun t : ℝ => t • y) := continuous_id.smul continuous_const
    obtain ⟨a,ha,ha'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht.2).mp
      (mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds (χ.open_target.mem_nhds hty)))
    apply (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht.2).mpr
    refine ⟨a,ha,fun s hts => ?_⟩
    have hs0 := ht.1.trans hts.1.le
    have hs1 := hts.2.le.trans ha.2
    have hseg (u : ℝ) (hu' : u ∈ Icc (0:ℝ) 1) : (0:X) + u • (s • y) ∈ χ.target := by
      rw [zero_add, smul_smul]
      rcases le_or_gt (u*s) t with hle | hgt
      · exact him (hleft ⟨mul_nonneg hu'.1 hs0, hle⟩)
      · exact ha' ⟨hgt, (mul_le_of_le_one_left hs0 hu'.2).trans_lt hts.2⟩
    have hdist := lifted_segment hg hχ hq.le hu 0 (s • y) hseg
    rw [zero_add, show χ.symm 0 = p by rw [← hp, χ.left_inv (hsub hpK)]] at hdist
    refine ⟨χ.symm (s • y), ⟨hR,hdist.trans (ENNReal.ofReal_le_ofReal ?_)⟩,
      χ.right_inv (ha' hts)⟩
    rw [norm_smul,Real.norm_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg y) hs1)
      (Real.sqrt_nonneg _)
  have hy' : (1:ℝ) • y ∈ χ.target := him (hall (right_mem_Icc.mpr zero_le_one))
  simpa using hy'

end Curvature.Harmonic
