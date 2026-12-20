import Curvature.Elliptic.DifferenceQuotient.Majorant

/-!
# Differentiating the flux commutator

In Step 1 of `st:cz-b:difference-quotient`, each differentiated component
is written as a single vector integral. The difference of coefficients
cancels the extra inverse scale from differentiating the kernel.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient
open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {x : Domain d}
    {q : Domain d → Coefficient d} {G : Domain d → Domain d}
    (ρ : Mollifier (Domain d)) {ε : ℝ} (hε : 0 < ε)

def commRow (A : Set (Domain d)) (q : Domain d → Coefficient d)
    (G : Domain d → Domain d) (i : Fin d) (x : Domain d) :=
  coord i (applyField q (ρ.convolve hε (A.indicator G))) x -
    coord i (ρ.convolve hε (A.indicator (applyField q G))) x

theorem coord_field (hq : ContDiffOn ℝ ∞ q Ω) (hg : ContDiff ℝ ∞ G) (hx : x ∈ Ω) (i : Fin d) :
    coord i (applyField q G) x =
      matrixAction d (q x) (coord i G x) + matrixAction d (coord i q x) (G x) := by
  have hd := ((hq.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hv := (hg.differentiable (by simp) x).hasFDerivAt
  exact DFunLike.congr_fun ((matrixAction d).hasFDerivAt_of_bilinear hd hv).fderiv (axis i)

def interaction (q : Domain d → Coefficient d) (i : Fin d) (x y v : Domain d) : Domain d :=
  coord i ρ.density (x-y) • matrixAction d (q x - q y) v +
    ρ.density (x-y) • matrixAction d (coord i q x) v

theorem commRow_integral (hq : ContDiffOn ℝ ∞ q Ω) (hA : IsCompact A) (hs : A ⊆ Ω)
    (hg : MemLp G 2 (volume.restrict A)) (hx : x ∈ Ω) (i : Fin d) :
    commRow ρ hε A q G i x =
      ∫ y, interaction (ρ.dilate hε) q i x y (A.indicator G y) := by
  have hgi := ((memLp_indicator_iff_restrict hA.measurableSet).mpr hg).locallyIntegrable (by norm_num)
  have hfi := ((memLp_indicator_iff_restrict hA.measurableSet).mpr
    (applyField_mem hq hA hs hg)).locallyIntegrable (by norm_num)
  let k := (ρ.dilate hε).density
  have hc : ContDiff ℝ ∞ k := (ρ.dilate hε).smooth
  have hk : HasCompactSupport k := (ρ.dilate hε).compact
  have hi {V : Domain d → Domain d} (hv : LocallyIntegrable V volume) :
      Integrable (fun y ↦ coord i k (x-y) • V y) :=
    hv.integrable_smul_left_of_hasCompactSupport (μ := volume)
      ((coord_smooth hc i).continuous.comp (Homeomorph.subLeft x).continuous)
      ((compact_directional hc hk [axis i]).comp_homeomorph (Homeomorph.subLeft x))
  have hc' {V : Domain d → Domain d} (hv : LocallyIntegrable V volume) :
      coord i (ρ.convolve hε V) x = ∫ y, coord i k (x-y) • V y :=
    ρ.directional_convolve hε hv [axis i] x
  let B := matrixAction d (q x)
  let D := matrixAction d (coord i q x)
  have hv := ρ.integrable_convolution hε hgi x
  rw [commRow,coord_field hq (ρ.contDiff_convolve hε hgi) hx,hc' hgi,hc' hfi,
    ← B.integral_comp_comm (hi hgi)]
  change (∫ y, B (coord i k (x-y) • A.indicator G y)) +
    D (∫ y, k (x-y) • A.indicator G y) - _ = _
  rw [← D.integral_comp_comm hv, ← integral_add (B.integrable_comp (hi hgi)) (D.integrable_comp hv)]
  erw [← integral_sub ((B.integrable_comp (hi hgi)).add (D.integrable_comp hv)) (hi hfi)]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  have hF : A.indicator (applyField q G) y = matrixAction d (q y) (A.indicator G y) := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy,indicator_of_mem hy]
      rfl
    · rw [indicator_of_notMem hy,indicator_of_notMem hy,map_zero]
  dsimp only [interaction, B, D, k, Pi.add_apply]
  rw [hF, map_smul, map_smul, map_sub, sub_apply, smul_sub]
  abel

theorem interaction_bound {L : ℝ} (hL : 0 ≤ L) (hq : ContDiffOn ℝ ∞ q Ω)
    (hs : A ⊆ Ω) (hb : ∀ z ∈ A, ∀ v, ‖fderiv ℝ q z v‖ ≤ L * ‖v‖)
    (hx : closedBall x ρ.radius ⊆ A) (i : Fin d) (y v : Domain d) :
    ‖interaction ρ q i x y v‖ ≤ L * (majorant ρ (x-y) * ‖v‖) := by
  have ha (B : Coefficient d) : ‖matrixAction d B v‖ ≤ ‖B‖ * ‖v‖ :=
    (euclideanOperator B).le_of_opNorm_le (opNorm_le_frobenius B) _
  have hx' := mem_closedBall_self (x := x) ρ.pos.le
  have hc : ‖coord i q x‖ ≤ L := by
    simpa [coord] using! hb x (hx hx') (axis i)
  have hd : ‖coord i ρ.density (x-y)‖ * ‖q x - q y‖ ≤
      ‖fderiv ℝ ρ.density (x-y)‖ * (L * ‖x-y‖) := by
    by_cases hy : y ∈ closedBall x ρ.radius
    · have hq' := (convex_closedBall x ρ.radius).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hq.contDiffAt (Ω.isOpen.mem_nhds (hs (hx hz)))).differentiableAt (by simp))
        (fun z hz => (fderiv ℝ q z).opNorm_le_bound hL (hb z (hx hz))) hy hx'
      refine mul_le_mul ?_ hq' (norm_nonneg _) (norm_nonneg _)
      simpa [coord] using (fderiv ℝ ρ.density (x-y)).le_opNorm (axis i)
    · have hn : x-y ∉ tsupport ρ.density := fun h =>
        hy (by simpa only [mem_closedBall,dist_comm y x,dist_eq_norm,dist_zero_right,sub_zero]
          using ρ.support h)
      have hz : fderiv ℝ ρ.density (x-y) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_fderiv_subset ℝ h))
      simp [coord,hz]
  unfold interaction
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (ρ.nonneg _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (ha _) (ρ.nonneg _))).trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (ρ.nonneg _)) (norm_nonneg _))).trans_eq ?_
  unfold majorant
  ring

end Curvature.Elliptic.DifferenceQuotient
