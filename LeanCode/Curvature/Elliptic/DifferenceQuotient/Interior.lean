import Curvature.Elliptic.DifferenceQuotient.Mollified

/-!
# Reduction of the interior estimate to the flux commutator

In Lemma 11.30, the term still to control is the divergence of the
difference between first multiplying by the coefficient and first
mollifying. This module isolates that convergence as the explicit
hypothesis `hR` of `interior_of_commutator`. The two mollifications use
one common compact neighbourhood of the support.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient

open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {η : Domain d → ℝ}
    {q : Domain d → Coefficient d} {a b L M : ℝ} {x : Domain d}
    {u f : Domain d → ℝ} {G : Domain d → Domain d}
    (ρ : Mollifier (Domain d)) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)

def applyField (q : Domain d → Coefficient d) (G : Domain d → Domain d) (x : Domain d) :=
  euclideanOperator (q x) (G x)

def regularize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : Set (Domain d)) (f : Domain d → E) (n : ℕ) :=
  ρ.convolve (hε n) (A.indicator f)

def commutator (A : Set (Domain d)) (q : Domain d → Coefficient d)
    (G : Domain d → Domain d) (n : ℕ) : Domain d → ℝ :=
  divergence (applyField q (regularize ρ hε A G n)) -
    divergence (regularize ρ hε A (applyField q G) n)

theorem applyField_measurable (hq : ContDiffOn ℝ ∞ q Ω) (hA : IsCompact A) (hs : A ⊆ Ω)
    (hg : MemLp G 2 (volume.restrict A)) :
    AEStronglyMeasurable (applyField q G) (volume.restrict A) :=
  by
    have hc : Continuous (fun p : Coefficient d × Domain d ↦ matrixAction d p.1 p.2) :=
      ((matrixAction d).continuous.comp continuous_fst).clm_apply continuous_snd
    have hm := (((hq.continuousOn.mono hs).aestronglyMeasurable
      (μ := volume) hA.measurableSet).prodMk hg.1)
    have hh := hc.comp_aestronglyMeasurable hm
    exact hh

theorem applyField_mem (hq : ContDiffOn ℝ ∞ q Ω) (hA : IsCompact A) (hs : A ⊆ Ω)
    (hg : MemLp G 2 (volume.restrict A)) :
    MemLp (applyField q G) 2 (volume.restrict A) := by
  obtain ⟨C,hC⟩ := hA.exists_bound_of_continuousOn (hq.continuousOn.mono hs)
  refine hg.of_le_mul (c := C) (applyField_measurable hq hA hs hg) ?_
  filter_upwards [ae_restrict_mem hA.measurableSet] with x hx using
    (euclideanOperator (q x)).le_of_opNorm_le ((opNorm_le_frobenius _).trans (hC x hx)) _

theorem closedBall_near {r δ : ℝ} (hr : r < δ) (hx : x ∈ K) :
    ∀ᶠ z in 𝓝 x, closedBall z r ⊆ interior (cthickening δ K) := by
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hr)] with z hz
  intro y hy
  have he : y ∈ ball x δ := by
    rw [mem_ball]
    exact (dist_triangle y z x).trans_lt (by linarith [mem_ball.mp hz, mem_closedBall.mp hy])
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (isOpen_ball.mem_nhds he)
    (ball_subset_closedBall.trans (closedBall_subset_cthickening hx δ)))

theorem local_convergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : Domain d → E} (hA : MeasurableSet A) (hK : IsCompact K) (hk : K ⊆ A)
    (hw : MemLp w 2 (volume.restrict A)) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (regularize ρ hε A w n - w) 2 (volume.restrict K)) atTop (𝓝 0) := by
  have hi := (memLp_indicator_iff_restrict hA).mpr hw
  have hl := ρ.tendsto_convolve (by norm_num) (by simp) hi hε ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ ↦ zero_le)
  intro n
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  simp only [Pi.sub_apply, indicator_of_mem (hk hx), regularize]

theorem mollified_flux (hK : IsCompact K) (hA : IsCompact A) (hs : A ⊆ Ω)
    (hg : MemLp G 2 (volume.restrict A)) (hq : ContDiffOn ℝ ∞ q Ω)
    (hw : HasWeakGradient Ω u G) (h : WeakDivergence Ω (applyField q G) f)
    (n : ℕ) (hball : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, closedBall z (ε n * ρ.radius) ⊆ interior A) :
    divergence (flux q (regularize ρ hε A u n)) =ᵐ[volume.restrict K]
      commutator ρ hε A q G n + regularize ρ hε A f n := by
  have hgi := ((memLp_indicator_iff_restrict hA.measurableSet).mpr hg).locallyIntegrable (by norm_num)
  have hfi := ((memLp_indicator_iff_restrict hA.measurableSet).mpr
    (applyField_mem hq hA hs hg)).locallyIntegrable (by norm_num)
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have he : flux q (regularize ρ hε A u n) =ᶠ[𝓝 x]
      applyField q (regularize ρ hε A G n) := by
    filter_upwards [hball x hx] with z hz
    exact congrArg (euclideanOperator (q z)) (mollified_gradient ρ (hε n) hw hgi hz hs)
  have hh : divergence (flux q (regularize ρ hε A u n)) x =
      divergence (applyField q (regularize ρ hε A G n)) x := by
    simp only [divergence, coord, he.fderiv_eq (𝕜 := ℝ)]
  have hd : divergence (regularize ρ hε A (applyField q G) n) x = regularize ρ hε A f n x :=
    mollified_divergence ρ (hε n) hfi h ((hball x hx).self_of_nhds.trans interior_subset) hs
  rw [hh, commutator, Pi.add_apply, Pi.sub_apply, hd, sub_add_cancel]

theorem interior_of_commutator {δ : ℝ} (hK : IsCompact K) (hδ : 0 < δ)
    (hs : cthickening δ K ⊆ Ω) (hq : ContDiffOn ℝ ∞ q Ω) (hη : ContDiff ℝ ∞ η)
    (hb : Bounds q η K a b L M) (hw : HasWeakGradient Ω u G)
    (hg : MemLp G 2 (volume.restrict (cthickening δ K)))
    (hf : MemLp f 2 (volume.restrict (cthickening δ K)))
    (h : WeakDivergence Ω (applyField q G) f)
    (ht : Tendsto ε atTop (𝓝 0)) (hr : ∀ n, ε n * ρ.radius < δ)
    (hR : Tendsto (fun n ↦ eLpNorm (commutator ρ hε (cthickening δ K) q G n)
      2 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ H : Domain d → Gradient d (Domain d),
      MemLp H 2 (volume.restrict (plateau η : Set (Domain d))) ∧
      HasWeakGradient (plateau η) G H ∧
      size H (volume.restrict (plateau η : Set (Domain d))) ≤
        constant d a b * (size f (volume.restrict (cthickening δ K)) +
          (L+M)*size G (volume.restrict (cthickening δ K))) := by
  let A := cthickening δ K
  have hA : IsCompact A := hK.cthickening
  have hk : K ⊆ A := fun _ hx ↦ closedBall_subset_cthickening hx _ (mem_closedBall_self hδ.le)
  have hsub : K ⊆ Ω := hk.trans hs
  have hμ := Measure.restrict_mono_set (volume : Measure (Domain d)) hk
  let v := regularize ρ hε A u
  have hu := (hw.1.integrableOn_compact_subset hs hA).integrable_indicator hA.measurableSet
  have hv (n) : ContDiff ℝ ∞ (v n) := ρ.contDiff_convolve (hε n) hu.locallyIntegrable
  have hgi := (memLp_indicator_iff_restrict hA.measurableSet).mpr hg
  have hfi := (memLp_indicator_iff_restrict hA.measurableSet).mpr hf
  have hd : Tendsto (fun n ↦ eLpNorm (gradient (v n)-G) 2 (volume.restrict K)) atTop (𝓝 0) := by
    refine (local_convergence ρ hε hA.measurableSet hK hk hg ht).congr fun n ↦ ?_
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact congrArg (· - G x) (mollified_gradient ρ (hε n) hw
      (hgi.locallyIntegrable (by norm_num)) (closedBall_near (hr n) hx).self_of_nhds hs).symm
  have hdiv : Tendsto (fun n ↦ eLpNorm (divergence (flux q (v n))-f) 2 (volume.restrict K))
      atTop (𝓝 0) := by
    have hh := hR.add (local_convergence ρ hε hA.measurableSet hK hk hf ht)
    rw [zero_add] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ ↦ zero_le) ?_
    intro n
    have he := mollified_flux ρ hε hK hA hs hg hq hw h n (fun _ hx ↦ closedBall_near (hr n) hx)
    have hme : AEStronglyMeasurable (regularize ρ hε A f n) (volume.restrict K) :=
      (ρ.contDiff_convolve (hε n) (hfi.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable
    have hmr : AEStronglyMeasurable (commutator ρ hε A q G n) (volume.restrict K) := by
      refine ((mem_divergence (hv n) hq hK hsub).1.sub hme).congr ?_
      exact (he.sub EventuallyEq.rfl).trans (EventuallyEq.of_eq (add_sub_cancel_right _ _))
    dsimp only
    rw [eLpNorm_congr_ae (he.sub (EventuallyEq.refl _ f)), add_sub_assoc]
    exact eLpNorm_add_le hmr (hme.sub (hf.mono_measure hμ).1) (by norm_num)
  obtain ⟨H, hH, -, hW, hbound⟩ := hessian_limit hK hsub hq hη hb hv
    (hg.mono_measure hμ) (hf.mono_measure hμ) hd hdiv
  refine ⟨H, hH, hW, hbound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add
    (ENNReal.toReal_mono hf.2.ne (eLpNorm_mono_measure _ hμ))
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hg.2.ne (eLpNorm_mono_measure _ hμ))
      (add_nonneg hb.d_nonneg hb.cutoff_nonneg)))
    (mul_nonneg (Nat.cast_nonneg _) (factor_nonneg _ _))

end Curvature.Elliptic.DifferenceQuotient
