import Curvature.Optical.Buffer.Freezing

/-!
# Angular comparison on faces and sections

`st:a19-optical-buffer:freezing`. The comparison of `Buffer/Freezing.lean` along the parametrized
arc is stated for the set of angles on the shorter arc, for both choices of the time measure, for
Euclidean coordinate gradients and for families supported in K. Equal angles are included.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere roundAngle)
open Metric (closedBall)
open PhaseSlab (sectionArea face)

theorem shortArc_self (α : Sphere) : shortArc α α = {α} := by
  have h0 : roundAngle α α = 0 := by
    rw [roundAngle,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,Real.arccos_one]
  have h1 : arcDir α α = 0 := by
    rw [arcDir,h0,Real.sin_zero,inv_zero,zero_smul]
  refine Set.ext fun θ => ?_
  simp only [shortArc,h0,Icc_self,mem_singleton_iff,exists_eq_left,mem_setOf_eq,Real.cos_zero,
    one_smul,h1,smul_zero,add_zero]
  exact Subtype.ext_iff.symm

/-- The endpoints lie on the arc. -/
theorem ShortPair.ends_mem {α ν : Sphere} (h : ShortPair α ν) :
    α ∈ shortArc α ν ∧ ν ∈ shortArc α ν :=
  ⟨h.mem_shortArc.mpr ⟨0,left_mem_Icc.mpr h.angle.1.le,h.arc_zero⟩,
    h.mem_shortArc.mpr ⟨_,right_mem_Icc.mpr h.angle.1.le,h.arc_end⟩⟩

variable {S Λ A I₀ C η R : ℝ} {ι : Type*} [Fintype ι]

namespace BufferSlab

variable {E : Type*} [NormedAddCommGroup E] (B : BufferSlab S Λ) (ρ v : ℝ) (θ : Sphere)
    (g : ℝ × Space → E)

/-- For `dλ = dt` on `[0,S]` these are the norms on the faces `H_{v,ϑ}`. -/
theorem levelNorm_volume : B.levelNorm (volume.restrict (Icc 0 S)) ρ v θ g =
    eLpNorm g 2 ((face B.phase v θ).restrict (Icc 0 S ×ˢ closedBall 0 ρ)) := by
  rw [levelNorm,timeFace_volume]

/-- For a unit point mass at `t_*` these are the norms on the sections `P_{t_*,v,ϑ}`. -/
theorem levelNorm_dirac {t : ℝ} (ht : t ∈ Icc 0 S) : B.levelNorm (Measure.dirac t) ρ v θ g =
    eLpNorm (fun x => g (t,x)) 2 ((sectionArea B.phase t v θ).restrict (closedBall 0 ρ)) := by
  have h1 : MeasurableEmbedding (Prod.mk t : Space → ℝ × Space) := measurableEmbedding_prodMk_left t
  have h2 : (Prod.mk t : Space → ℝ × Space) ⁻¹' (Icc 0 S ×ˢ closedBall 0 ρ) = closedBall 0 ρ :=
    Set.ext fun x => ⟨fun h => h.2,fun h => ⟨ht,h⟩⟩
  rw [levelNorm,timeFace_dirac,h1.restrict_map,h2,h1.eLpNorm_map_measure]
  rfl

theorem timeFace_norm_volume : eLpNorm g 2 (B.timeFace (volume.restrict (Icc 0 S)) v θ) =
    eLpNorm g 2 (face B.phase v θ) := by rw [timeFace_volume]

theorem timeFace_norm_dirac (t : ℝ) : eLpNorm g 2 (B.timeFace (Measure.dirac t) v θ) =
    eLpNorm (fun x => g (t,x)) 2 (sectionArea B.phase t v θ) := by
  rw [timeFace_dirac,(measurableEmbedding_prodMk_left t).eLpNorm_map_measure]
  rfl

end BufferSlab

namespace BufferInput

variable (Q : BufferInput S Λ A I₀ C η R)

/-- The conclusions of the angular comparison between α and ν at the level v, for the time measure
m and the bound M. The last field is the version for families supported in K. -/
structure ArcComparison (m : Measure ℝ) (F : ℝ × Space → Sphere → EuclideanSpace ℝ ι)
    (α ν : Sphere) (v : ℝ) (M : ℝ≥0∞) : Prop where
  ends : Q.levelNorm m (3*R) v α (fun p => F p α - F p ν) ≤
    ENNReal.ofReal (freezeConst A Λ I₀ R * ‖α.val - ν.val‖) * M
  arc : ∀ θ ∈ shortArc α ν, Q.levelNorm m (3*R) v α (fun p => F p θ - F p ν) ≤
    ENNReal.ofReal (2 * freezeConst A Λ I₀ R * ‖α.val - ν.val‖) * M
  equal : α = ν → ∀ p, F p α - F p ν = 0
  whole : (∀ θ ∈ shortArc α ν, ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → 3*R < ‖p.2‖ → F p θ = 0) →
    eLpNorm (fun p => F p α - F p ν) 2 (Q.timeFace m v α) ≤
        ENNReal.ofReal (freezeConst A Λ I₀ R * ‖α.val - ν.val‖) * M ∧
      ∀ θ ∈ shortArc α ν, eLpNorm (fun p => F p θ - F p ν) 2 (Q.timeFace m v α) ≤
        ENNReal.ofReal (2 * freezeConst A Λ I₀ R * ‖α.val - ν.val‖) * M

variable {Q} {m : Measure ℝ} [IsFiniteMeasure m] (hm : ∀ᵐ t ∂m, t ∈ Icc 0 S)
    {F : ℝ × Space → Sphere → EuclideanSpace ℝ ι} (hF : SlabArray S F) {α ν : Sphere}
    (hd : ‖α.val - ν.val‖ ≤ BufferSlab.angleConst A Λ I₀ (3*R)) {M : ℝ≥0∞}
include hm hF hd

/-- **Angular comparison with a fixed comparison level**, for every finite time measure on
`[0,S]`. -/
theorem freezing (hM : ∀ θ ∈ shortArc α ν, ∀ s,
      Q.levelNorm m (radiusTwo A Λ R) s θ (gradSize Q.toBufferSlab F θ) +
        Q.levelNorm m (radiusTwo A Λ R) s θ (angleSize F θ) ≤ M) (v : ℝ) :
    Q.ArcComparison m F α ν v M := by
  obtain ⟨c,hc⟩ : ∃ c, c = freezeConst A Λ I₀ R := ⟨_,rfl⟩
  have hc0 : 0 ≤ c := by
    have h1 := zero_lt_one.trans_le Q.charts.one_le
    have h2 := zero_lt_one.trans_le Q.constants_pos.1
    rw [hc,freezeConst]
    positivity
  have hw (g : ℝ × Space → EuclideanSpace ℝ ι)
      (hg : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → 3*R < ‖p.2‖ → g p = 0) :
      eLpNorm g 2 (Q.timeFace m v α) = Q.levelNorm m (3*R) v α g := by
    have hK : MeasurableSet (Icc 0 S ×ˢ closedBall (0:Space) (3*R)) :=
      measurableSet_Icc.prod measurableSet_closedBall
    rw [BufferSlab.levelNorm,← eLpNorm_indicator_eq_eLpNorm_restrict hK]
    refine eLpNorm_congr_ae ?_
    filter_upwards [BufferSlab.timeFace_ae (B := Q.toBufferSlab) (v := v) (θ := α) hm] with p hp
    by_cases hx : ‖p.2‖ ≤ 3*R
    · rw [indicator_of_mem (show p ∈ Icc 0 S ×ˢ closedBall (0:Space) (3*R) from
        ⟨hp.1,mem_closedBall_zero_iff.mpr hx⟩)]
    · rw [hg p hp.1 (not_le.mp hx),indicator_of_notMem fun h1 =>
        hx (mem_closedBall_zero_iff.mp h1.2)]
  have hends : Q.levelNorm m (3*R) v α (fun p => F p α - F p ν) ≤
        ENNReal.ofReal (c * ‖α.val - ν.val‖) * M ∧
      ∀ θ ∈ shortArc α ν, Q.levelNorm m (3*R) v α (fun p => F p θ - F p ν) ≤
        ENNReal.ofReal (2 * c * ‖α.val - ν.val‖) * M := by
    rcases eq_or_ne α ν with rfl | hne
    · have h0 : Q.levelNorm m (3*R) v α (fun p => F p α - F p α) = 0 := by
        simp only [sub_self]
        exact eLpNorm_zero
      refine ⟨h0.trans_le zero_le,fun θ hθ => ?_⟩
      rw [shortArc_self,mem_singleton_iff] at hθ
      rw [hθ]
      exact h0.trans_le zero_le
    · have h := Q.shortPair hne hd
      have h1 (θ : Sphere) (hθ : θ ∈ shortArc α ν) :
          Q.levelNorm m (3*R) v α (fun p => F p θ - F p α) ≤
            ENNReal.ofReal (c * ‖α.val - ν.val‖) * M := by
        obtain ⟨τ,hτ,rfl⟩ := h.mem_shortArc.mp hθ
        exact hc ▸ Q.arc_bound hm hF h hd hτ v fun σ hσ => hM _ (h.mem_shortArc.mpr ⟨σ,hσ,rfl⟩)
      have h2 : Q.levelNorm m (3*R) v α (fun p => F p α - F p ν) ≤
          ENNReal.ofReal (c * ‖α.val - ν.val‖) * M :=
        (eLpNorm_sub_comm (fun p => F p α) (fun p => F p ν) 2 _).trans_le (h1 ν h.ends_mem.2)
      refine ⟨h2,fun θ hθ => ?_⟩
      have h3 (θ : Sphere) : AEStronglyMeasurable (fun p => F p θ)
          ((Q.timeFace m v α).restrict (Icc 0 S ×ˢ closedBall 0 (3*R))) :=
        slab_strong (hF.global_borel Q.pos.le θ) _ _ _
      have h4 : (fun p => F p θ - F p ν) = (fun p => F p θ - F p α) + fun p => F p α - F p ν :=
        funext fun p => (sub_add_sub_cancel _ _ _).symm
      rw [h4]
      refine (eLpNorm_add_le ((h3 θ).sub (h3 α)) ((h3 α).sub (h3 ν)) one_le_two).trans
        ((add_le_add (h1 θ hθ) h2).trans_eq ?_)
      rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      ring
  have hmem : α ∈ shortArc α ν ∧ ν ∈ shortArc α ν := by
    rcases eq_or_ne α ν with rfl | hne
    · rw [shortArc_self]
      exact ⟨rfl,rfl⟩
    · exact (Q.shortPair hne hd).ends_mem
  rw [hc] at hends
  refine ⟨hends.1,hends.2,fun h p => by rw [h,sub_self],fun h0 => ⟨?_,fun θ hθ => ?_⟩⟩
  · rw [hw _ fun p hp hx => by rw [h0 α hmem.1 p hp hx,h0 ν hmem.2 p hp hx,sub_zero]]
    exact hends.1
  · rw [hw _ fun p hp hx => by rw [h0 θ hθ p hp hx,h0 ν hmem.2 p hp hx,sub_zero]]
    exact hends.2 θ hθ

/-- With Euclidean coordinate gradients in the hypothesis the conclusions hold with the additional
factor `√Λ`. -/
theorem freezing_coordinate (hM : ∀ θ ∈ shortArc α ν, ∀ s,
      Q.levelNorm m (radiusTwo A Λ R) s θ (coordSize F θ) +
        Q.levelNorm m (radiusTwo A Λ R) s θ (angleSize F θ) ≤ M) (v : ℝ) :
    Q.ArcComparison m F α ν v (ENNReal.ofReal (√Λ) * M) := by
  refine freezing hm hF hd (fun θ hθ s => ?_) v
  have hΛ : 1 ≤ √Λ := Real.one_le_sqrt.mpr Q.one_le_Λ
  have h1 : Q.levelNorm m (radiusTwo A Λ R) s θ (gradSize Q.toBufferSlab F θ) ≤
      ENNReal.ofReal (√Λ) * Q.levelNorm m (radiusTwo A Λ R) s θ (coordSize F θ) := by
    have h2 := eLpNorm_const_smul_le (𝕜 := ℝ) (c := √Λ) (p := 2) (f := coordSize F θ)
      (μ := (Q.timeFace m s θ).restrict (Icc 0 S ×ˢ closedBall 0 (radiusTwo A Λ R)))
    rw [Real.enorm_of_nonneg (Real.sqrt_nonneg Λ)] at h2
    refine (eLpNorm_mono_ae ?_).trans h2
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_closedBall)] with p hp
    have h3 : 0 ≤ gradSize Q.toBufferSlab F θ p := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg h3]
    exact (SlabArray.gradSize_le hp.1 Q.toBufferSlab θ p.2).trans (le_abs_self _)
  refine (add_le_add h1 (le_mul_of_one_le_left zero_le ?_)).trans
    ((mul_add _ _ _).symm.trans_le (mul_le_mul_right (hM θ hθ s) _))
  rwa [ENNReal.one_le_ofReal]

omit hm [IsFiniteMeasure m] in
/-- The comparison on the faces, `dλ = dt` on `[0,S]`. -/
theorem freezing_face (hM : ∀ θ ∈ shortArc α ν, ∀ s,
      eLpNorm (gradSize Q.toBufferSlab F θ) 2
          ((face Q.phase s θ).restrict (Icc 0 S ×ˢ closedBall 0 (radiusTwo A Λ R))) +
        eLpNorm (angleSize F θ) 2
          ((face Q.phase s θ).restrict (Icc 0 S ×ˢ closedBall 0 (radiusTwo A Λ R))) ≤ M) (v : ℝ) :
    Q.ArcComparison (volume.restrict (Icc 0 S)) F α ν v M ∧
      eLpNorm (fun p => F p α - F p ν) 2
          ((face Q.phase v α).restrict (Icc 0 S ×ˢ closedBall 0 (3*R))) ≤
        ENNReal.ofReal (freezeConst A Λ I₀ R * ‖α.val - ν.val‖) * M := by
  have h1 := freezing (ae_restrict_mem measurableSet_Icc) hF hd (M := M) (fun θ hθ s => by
    rw [BufferSlab.levelNorm_volume,BufferSlab.levelNorm_volume]
    exact hM θ hθ s) v
  refine ⟨h1,?_⟩
  rw [← BufferSlab.levelNorm_volume]
  exact h1.ends

omit hm [IsFiniteMeasure m] in
/-- The comparison on the sections at a fixed time `t_*`, for the unit point mass. -/
theorem freezing_section {t : ℝ} (ht : t ∈ Icc 0 S) (hM : ∀ θ ∈ shortArc α ν, ∀ s,
      eLpNorm (fun x => gradSize Q.toBufferSlab F θ (t,x)) 2
          ((sectionArea Q.phase t s θ).restrict (closedBall 0 (radiusTwo A Λ R))) +
        eLpNorm (fun x => angleSize F θ (t,x)) 2
          ((sectionArea Q.phase t s θ).restrict (closedBall 0 (radiusTwo A Λ R))) ≤ M) (v : ℝ) :
    Q.ArcComparison (Measure.dirac t) F α ν v M ∧
      eLpNorm (fun x => F (t,x) α - F (t,x) ν) 2
          ((sectionArea Q.phase t v α).restrict (closedBall 0 (3*R))) ≤
        ENNReal.ofReal (freezeConst A Λ I₀ R * ‖α.val - ν.val‖) * M := by
  have h1 := freezing (m := Measure.dirac t) ((ae_dirac_iff measurableSet_Icc).mpr ht) hF hd
    (M := M) (fun θ hθ s => by
      rw [BufferSlab.levelNorm_dirac _ _ _ _ _ ht,BufferSlab.levelNorm_dirac _ _ _ _ _ ht]
      exact hM θ hθ s) v
  exact ⟨h1,(BufferSlab.levelNorm_dirac Q.toBufferSlab (3*R) v α
    (fun p => F p α - F p ν) ht).symm.trans_le h1.ends⟩

end BufferInput
end Curvature.Optical.Buffer
