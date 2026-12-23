import Curvature.Restart.Completed.Background.Hessian
import Curvature.Restart.Completed.Spaces.Volume
import Curvature.Restart.Completed.WeakCalculus
import Curvature.Sobolev.Homogeneous

/-!
# The Hessian on one leaf

Step 1 of `st:restart:completed-wave:spaces`. The connection term is bounded in `L²` by the `L³`
norm of the derivatives of the metric and the `L⁶` norm of the covector. For coordinate data the
`L⁶` norm comes from the Sobolev inequality for the covector. For geometric data it comes from the
same inequality for the scalar `|p|_g`, whose weak derivative is at most `|∇p|_g`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form christoffel)
open Sobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {G : Domain 3 → Form (Domain 3)} {Λ L : ℝ} {p : Domain 3 → Domain 3 →L[ℝ] F}
    {P : Domain 3 → Domain 3 →L[ℝ] Domain 3 →L[ℝ] F}

/-- A smooth metric on `ℝ³` between `Λ⁻¹e` and `Λe` with first derivatives at most `L` in
`L³(dx)`, for the Euclidean square sum. -/
structure SliceMetric (G : Domain 3 → Form (Domain 3)) (Λ L : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  elliptic : ∀ x, Elliptic (G x) Λ
  nonneg : 0 ≤ L
  slope : eLpNorm (fun x => arr₃ (fderiv ℝ G x)) 3 volume ≤ ENNReal.ofReal L

/-- The connection term `Γp` of a covector field. -/
def conn (G : Domain 3 → Form (Domain 3)) (p : Domain 3 → Domain 3 →L[ℝ] F) (x : Domain 3) :
    Domain 3 →L[ℝ] Domain 3 →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ (Domain 3) (Domain 3) F (p x)).comp (christoffel G x)

theorem covariant_conn (x : Domain 3) : covariant G p P x = P x - conn G p x := rfl

/-- The Sobolev inequality for a covector with square integrable derivatives. -/
theorem covector_six [FiniteDimensional ℝ F] (h : LocalH1 ⊤ p P)
    (hp : MemLp (fun x => arr (p x)) 2 volume) (hP : MemLp (fun x => arr₂ (P x)) 2 volume) :
    MemLp (fun x => arr (p x)) 6 volume ∧ eLpNorm (fun x => arr (p x)) 6 volume ≤
      ENNReal.ofReal S₃ * eLpNorm (fun x => arr₂ (P x)) 2 volume := by
  have := Homogeneous.h1_l6 ℝ (f := fun x => arr (p x)) (G := fun x => arr₂ (P x)) hp
    (fun j => HasWeakDeriv.postcomp (h.weak j) (arrE 3 F).toContinuousLinearMap)
    (memLp_piLp_iff.mp hP)
  exact ⟨this.1,this.2.1⟩

theorem localH1_measurable (h : LocalH1 ⊤ p P) :
    AEStronglyMeasurable p volume ∧ AEStronglyMeasurable P volume := by
  have hv := localSquare_locallyIntegrable h.value
  have hf := localSquare_locallyIntegrable h.first
  rw [Opens.coe_top,locallyIntegrableOn_univ] at hv hf
  exact ⟨hv.aestronglyMeasurable,hf.aestronglyMeasurable⟩

namespace SliceMetric

variable (hG : SliceMetric G Λ L)
include hG

theorem pos : 0 < Λ := (hG.elliptic 0).pos

theorem positive : IsPositiveOn G (⊤ : Opens (Domain 3)) :=
  isPositiveOn_of (Opens.isOpen _) hG.smooth.contDiffOn (fun x _ => (hG.elliptic x).symm)
    fun x _ => (hG.elliptic x).positive.pos

theorem christoffel_continuous : Continuous (christoffel G) := by
  have h := hG.positive.smooth_christoffel.continuousOn
  rwa [Opens.coe_top,continuousOn_univ] at h

/-- `‖Γ‖₃ ≤ 3ΛL/2`. -/
theorem christoffel_three : eLpNorm (fun x => arr₂ (christoffel G x)) 3 volume ≤
    ENNReal.ofReal (3 * Λ * L / 2) := by
  have hΛ := hG.pos
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (.of_forall fun x =>
    christoffel_array hG.positive.toIsMetricOn (mem_univ x) (hG.elliptic x)) 3
  refine h.trans ((mul_le_mul_right hG.slope _).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem conn_measurable (hp : AEStronglyMeasurable p volume) :
    AEStronglyMeasurable (conn G p) volume :=
  connection_measurable hp hG.christoffel_continuous.aestronglyMeasurable

theorem covariant_measurable (hp : AEStronglyMeasurable p volume)
    (hP : AEStronglyMeasurable P volume) : AEStronglyMeasurable (covariant G p P) volume :=
  hP.sub (hG.conn_measurable hp)

/-- `‖Γp‖₂ ≤ (3ΛL/2) ‖p‖₆`. -/
theorem conn_two (hp : AEStronglyMeasurable p volume) :
    eLpNorm (fun x => arr₂ (conn G p x)) 2 volume ≤
      ENNReal.ofReal (3 * Λ * L / 2) * eLpNorm (fun x => arr (p x)) 6 volume := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have h₁ : AEStronglyMeasurable (fun x => ‖arr₂ (christoffel G x)‖)
      (volume : Measure (Domain 3)) :=
    ((arrE₂ 3 (Domain 3)).continuous.comp hG.christoffel_continuous).norm.aestronglyMeasurable
  have h₂ : AEStronglyMeasurable (fun x => ‖arr (p x)‖) (volume : Measure (Domain 3)) :=
    ((arrE 3 F).continuous.comp_aestronglyMeasurable hp).norm
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 3) (q := 6) (r := 2) h₁ h₂
    (fun a b => a * b) 1 (.of_forall fun x => by rw [norm_mul,NNReal.coe_one,one_mul])
  rw [ENNReal.coe_one,one_mul,eLpNorm_norm,eLpNorm_norm] at h
  refine ((eLpNorm_mono fun x => ?_).trans h).trans (mul_le_mul_left hG.christoffel_three _)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact connection_array _ _

/-- The Hessian from the coordinate array. -/
theorem covariant_two (hp : AEStronglyMeasurable p volume) (hP : AEStronglyMeasurable P volume) :
    eLpNorm (fun x => arr₂ (covariant G p P x)) 2 volume ≤
      eLpNorm (fun x => arr₂ (P x)) 2 volume +
        ENNReal.ofReal (3 * Λ * L / 2) * eLpNorm (fun x => arr (p x)) 6 volume := by
  refine (eLpNorm_sub_le (f := fun x => arr₂ (P x)) (g := fun x => arr₂ (conn G p x))
    ((arrE₂ 3 F).continuous.comp_aestronglyMeasurable hP)
    ((arrE₂ 3 F).continuous.comp_aestronglyMeasurable (hG.conn_measurable hp))
      (by norm_num)).trans ?_
  exact add_le_add_right (hG.conn_two hp) _

/-- The coordinate array from the Hessian. -/
theorem partial_two (hp : AEStronglyMeasurable p volume) (hP : AEStronglyMeasurable P volume) :
    eLpNorm (fun x => arr₂ (P x)) 2 volume ≤
      eLpNorm (fun x => arr₂ (covariant G p P x)) 2 volume +
        ENNReal.ofReal (3 * Λ * L / 2) * eLpNorm (fun x => arr (p x)) 6 volume := by
  have he : (fun x => arr₂ (P x)) =
      (fun x => arr₂ (covariant G p P x)) + fun x => arr₂ (conn G p x) := by
    funext x
    rw [Pi.add_apply,covariant_conn,arr₂_sub,sub_add_cancel]
  rw [he]
  refine (eLpNorm_add_le
    ((arrE₂ 3 F).continuous.comp_aestronglyMeasurable (hG.covariant_measurable hp hP))
    ((arrE₂ 3 F).continuous.comp_aestronglyMeasurable (hG.conn_measurable hp))
      (by norm_num)).trans ?_
  exact add_le_add_right (hG.conn_two hp) _

/-- Coordinate data: the Hessian array is at most `1 + 3ΛLS₃/2` times `D_xp`. -/
theorem hessian_forward [FiniteDimensional ℝ F] (h : LocalH1 ⊤ p P)
    (hp : MemLp (fun x => arr (p x)) 2 volume) (hP : MemLp (fun x => arr₂ (P x)) 2 volume) :
    eLpNorm (fun x => arr₂ (covariant G p P x)) 2 volume ≤
      ENNReal.ofReal (1 + 3 * Λ * L * S₃ / 2) * eLpNorm (fun x => arr₂ (P x)) 2 volume := by
  obtain ⟨m₁,m₂⟩ := localH1_measurable h
  have hΛ := hG.pos
  have hL := hG.nonneg
  have hS := S₃_pos
  refine (hG.covariant_two m₁ m₂).trans ((add_le_add_right
    (mul_le_mul_right (covector_six h hp hP).2 _) _).trans (le_of_eq ?_))
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← one_add_mul,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  congr 2
  ring

/-- Geometric data: the scalar `|p|_g` gives `‖p‖₆ ≤ S₃Λ^{7/4}‖∇p‖₂`. -/
theorem covector_six_geometric [CompleteSpace F] (h : LocalH1 ⊤ p P)
    (hp : MemLp (fun x => arr (p x)) 2 volume)
    (hH : eLpNorm (fun x => length₂ (G x) (covariant G p P x)) 2 (leafVolume G) < ⊤) :
    eLpNorm (fun x => arr (p x)) 6 volume ≤ ENNReal.ofReal (S₃ * Λ ^ (7/4:ℝ)) *
      eLpNorm (fun x => length₂ (G x) (covariant G p P x)) 2 (leafVolume G) := by
  have hΛ := hG.pos
  have hw := length_weak hG.positive h
  set D := fun x => Completed.slope (G x) (covariant G p P x) (p x) 0
  have hm := localSquare_locallyIntegrable hw.value
  have hd := localSquare_locallyIntegrable hw.first
  rw [Opens.coe_top,locallyIntegrableOn_univ] at hm hd
  have hl (x) : ‖length (G x) (p x)‖ = length (G x) (p x) :=
    Real.norm_of_nonneg (Real.sqrt_nonneg _)
  have hv : MemLp (fun x => length (G x) (p x)) 2 volume := by
    refine hp.norm.const_mul (√Λ) |>.mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [hl]
    exact ((hG.elliptic x).length_bounds (p x)).2
  have hb : eLpNorm (fun x => arr (D x)) 2 volume ≤ ENNReal.ofReal (Λ ^ (1/2 + 3/4:ℝ)) *
      eLpNorm (fun x => length₂ (G x) (covariant G p P x)) 2 (leafVolume G) := by
    have h₁ : eLpNorm (fun x => arr (D x)) 2 volume ≤ ENNReal.ofReal (Λ ^ (1/2:ℝ)) *
        eLpNorm (fun x => length₂ (G x) (covariant G p P x)) 2 volume := by
      refine pointwise_norm (Λ := Λ) fun x => ?_
      have h₂ : ‖length₂ (G x) (covariant G p P x)‖ = length₂ (G x) (covariant G p P x) :=
        Real.norm_of_nonneg (Real.sqrt_nonneg _)
      rw [h₂,← Real.sqrt_eq_rpow]
      exact ((hG.elliptic x).length_bounds (D x)).1.trans (mul_le_mul_of_nonneg_left
        ((hG.elliptic x).positive.slope_le _ _ _) (Real.sqrt_nonneg _))
    refine h₁.trans ?_
    rw [← power_mul hΛ,mul_assoc]
    refine mul_le_mul_right ((eLpNorm_le_leaf hG.elliptic (by norm_num) _).trans (le_of_eq ?_)) _
    norm_num
  have hD : MemLp (fun x => arr (D x)) 2 volume :=
    ⟨(arrE 3 ℝ).continuous.comp_aestronglyMeasurable hd.aestronglyMeasurable,
      hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH)⟩
  have hs := (Homogeneous.h1_l6 ℝ (f := fun x => length (G x) (p x)) (G := fun x => arr (D x)) hv
    (fun j => hw.weak j) (memLp_piLp_iff.mp hD)).2.1
  calc eLpNorm (fun x => arr (p x)) 6 volume
      ≤ ENNReal.ofReal (Λ ^ (1/2:ℝ)) * eLpNorm (fun x => length (G x) (p x)) 6 volume := by
        refine pointwise_norm (Λ := Λ) fun x => ?_
        rw [hl,← Real.sqrt_eq_rpow]
        exact ((hG.elliptic x).length_bounds (p x)).1
    _ ≤ ENNReal.ofReal (Λ ^ (1/2:ℝ)) * (ENNReal.ofReal S₃ * (ENNReal.ofReal (Λ ^ (1/2 + 3/4:ℝ)) *
          eLpNorm (fun x => length₂ (G x) (covariant G p P x)) 2 (leafVolume G))) :=
        mul_le_mul_right (hs.trans (mul_le_mul_right hb _)) _
    _ = _ := by
        rw [← mul_assoc,← mul_assoc,mul_comm (ENNReal.ofReal (Λ ^ (1/2:ℝ))),mul_assoc (_ : ℝ≥0∞) _
          (ENNReal.ofReal (Λ ^ (1/2 + 3/4:ℝ))),power_mul hΛ,← ENNReal.ofReal_mul S₃_pos.le]
        norm_num

/-- Geometric data: `‖D_xp‖₂ ≤ Λ^{7/4}(1 + 3ΛLS₃/2)‖∇p‖₂`. -/
theorem hessian_backward [CompleteSpace F] (h : LocalH1 ⊤ p P)
    (hp : MemLp (fun x => arr (p x)) 2 volume)
    (hH : eLpNorm (fun x => length₂ (G x) (covariant G p P x)) 2 (leafVolume G) < ⊤) :
    eLpNorm (fun x => arr₂ (P x)) 2 volume ≤
      ENNReal.ofReal (Λ ^ (7/4:ℝ) * (1 + 3 * Λ * L * S₃ / 2)) *
        eLpNorm (fun x => length₂ (G x) (covariant G p P x)) 2 (leafVolume G) := by
  obtain ⟨m₁,m₂⟩ := localH1_measurable h
  have hΛ := hG.pos
  have hL := hG.nonneg
  have hS := S₃_pos
  have hr := Real.rpow_pos_of_pos hΛ (7/4)
  have h₁ := (eLpNorm_length₂ hG.elliptic (p := 2) (by norm_num) (covariant G p P)).2
  have he : (1:ℝ) + 3 / (2 * (2:ℝ≥0∞).toReal) = 7/4 := by norm_num
  rw [he] at h₁
  refine (hG.partial_two m₁ m₂).trans ((add_le_add h₁ (mul_le_mul_right
    (hG.covector_six_geometric h hp hH) _)).trans (le_of_eq ?_))
  rw [← mul_assoc,← add_mul,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hr.le (by positivity)]
  congr 2
  ring

end SliceMetric

end Curvature.Restart.Completed
