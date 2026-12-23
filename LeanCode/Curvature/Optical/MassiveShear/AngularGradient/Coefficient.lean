import Curvature.Optical.MassiveShear.AngularGradient.Velocity

/-!
# Bounds of the angular coefficients on a cut

For `st:fd116-2:angular-gradient`. The setting bounds the angular velocity `A` of the normal by `K`
everywhere and the angular derivative of the null form in `L²` with the time maximum inside. Hence
the components of `A` in the parallel frame are coefficients of multiplication operators on the
order `-1/2`, with a constant which depends on `K` only.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space planeAt)
open CutTrace (Coefficient)
open Heat.Parameter (Time)
open Sharp (X)
open Transverse (Sized)

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ)

theorem Φ_continuousOn : ContinuousOn F.Φ (ClosedData.cylinder 0 S X) := fun _ hz =>
  (F.along hz).chart.continuousWithinAt

/-- The size of a screen tensor is continuous along the face, the caps included. -/
theorem mag_continuousOn {r : ℕ} {A : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hA : G.phase.ScreenTensor θ A) :
    ContinuousOn (G.mag θ A ∘ F.Φ) (ClosedData.cylinder 0 S X) :=
  (F.comp_contDiffOn hA).continuousOn.norm.congr fun _ hz => (F.norm_comp hz A).symm

/-- The speed of the normal is continuous along the face. -/
theorem speed_continuousOn (ϑ : planeAt θ) :
    ContinuousOn (G.speed ϑ ∘ F.Φ) (ClosedData.cylinder 0 S X) := by
  have hm : MapsTo F.Φ (ClosedData.cylinder 0 S X) (ClosedData.cylinder 0 S Space) :=
    fun _ hz => ⟨hz.1,mem_univ _⟩
  have h₁ := (G.slabMetric_smooth θ).continuousOn.comp F.Φ_continuousOn hm
  have h₂ : ContinuousOn (fun z => G.phase.W (F.Φ z) θ (direction θ ϑ))
      (ClosedData.cylinder 0 S X) :=
    (G.velocity_smooth (direction θ ϑ)).continuousOn.comp F.Φ_continuousOn hm
  exact (Real.continuous_sqrt.comp_continuousOn ((h₁.clm_apply h₂).clm_apply h₂)).congr
    fun _ hz => G.speed_eq ϑ hz.1

variable {K h η : ℝ} {prof : Heat.Profiles} (hb : F.Bounds K h η prof) {t : ℝ} (ht : t ∈ Icc 0 S)
include hb ht

/-- A screen tensor with a sectional bound is small in `L²`. -/
theorem tensor_square {r : ℕ} {A : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hA : G.phase.ScreenTensor θ A) (hB : F.sectional (G.mag θ A) ≤ ENNReal.ofReal (K*η)) :
    Sized 2 (fun y => G.mag θ A (F.Φ (t,y))) (2*(K*η)) := by
  refine ⟨RaySup.slice (F.mag_continuousOn hA) ht,mul_nonneg zero_le_two (F.size_nonneg hb ht),?_⟩
  have h₁ : F.leaf 2 (G.mag θ A) t ≤ ENNReal.ofReal (K*η) := le_self_add.trans
    ((le_iSup₂ (f := fun (t : ℝ) (_ : t ∈ Icc 0 S) =>
      F.leaf 2 (G.mag θ A) t + F.leaf 4 (G.mag θ A) t) t ht).trans hB)
  refine (F.volume_leaf hb.slices hb.small one_le_two (by norm_num) (G.mag θ A) ht).trans
    ((mul_le_mul' le_rfl h₁).trans_eq ?_)
  rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]

variable {ϑ : planeAt θ} (hϑ : ‖ϑ‖ = 1)
include hϑ

omit ht in
/-- The angular velocity of the normal is at most `K`. -/
theorem speed_le {z : ℝ × X} (hz : z ∈ ClosedData.cylinder 0 S X) : G.speed ϑ (F.Φ z) ≤ K :=
  (le_abs_self _).trans (F.bulk_everywhere (F.speed_continuousOn ϑ)
    (zero_le_one.trans (hb.slices ⟨z.1,hz.1⟩).one) (hb.velocity ϑ hϑ) hz)

/-- The angular derivative of the null form is small in `L²`. -/
theorem dchi_square : Sized 2 (fun y => G.mag θ (fun p => two (G.phase.dchi p θ (direction θ ϑ)))
    (F.Φ (t,y))) (K*η) := by
  have hs : G.phase.ScreenTensor θ fun p => two (G.phase.dchi p θ (direction θ ϑ)) := by
    have h := dang_tensor (chi_screen G.phase) (mem_univ θ) (direction θ ϑ)
    simpa only [PositivePhase.dchi,PositivePhase.dang₂,two_untwo] using h
  have hc := F.mag_continuousOn hs
  exact ⟨RaySup.slice hc ht,F.size_nonneg hb ht,(F.section_two hc ht).trans
    (le_self_add.trans (hb.angular ϑ hϑ))⟩

end Face

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S) {ϑ : planeAt θ} (hϑ : ‖ϑ‖ = 1)
include hϑ

theorem velocity_sum (y : X) :
    ∑ a, (D.sheet v θ t).velocity (direction θ ϑ) a y ^ 2 ≤ K^2 := by
  have hz : (t.val,y) ∈ ClosedData.cylinder 0 S X := ClosedData.mem (p := (t.val,y)) t.property
  have h₁ := (D.face v θ).speed_le (D.bounds v θ) hϑ hz
  rw [D.speed_eq ϑ (p := (D.face v θ).Φ (t.val,y)) t.property] at h₁
  rw [(D.sheet v θ t).velocity_sq]
  exact (Real.sqrt_le_left D.K_pos.le).mp h₁

theorem velocity_le (a : Fin 2) (y : X) :
    |(D.sheet v θ t).velocity (direction θ ϑ) a y| ≤ K := by
  refine abs_le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun a => (D.sheet v θ t).velocity (direction θ ϑ) a y ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)).trans (D.velocity_sum v θ t hϑ y)) D.K_pos.le

omit hϑ in
/-- The connection of the parallel frame is small in `L²`. -/
theorem rotation_square : eLpNorm (fun y => ‖(D.cut v θ t).Γ y‖) 2 volume ≤
    ENNReal.ofReal (K*η) := by
  rw [eLpNorm_norm]
  exact (((le_add_self (a := eLpNorm (D.cut v θ t).Γ 2 volume)).trans le_self_add).trans
    le_self_add).trans (D.plane v θ t).bounds.derivative

/-- The bound of the angular coefficients. -/
def _root_.Curvature.Optical.MassiveShear.velocityCost (K : ℝ) : ℝ := 12*K^2

/-- The components of the angular velocity are coefficients on every cut. -/
theorem velocity_coefficient (a : Fin 2) :
    Coefficient ((D.sheet v θ t).velocity (direction θ ϑ) a) (velocityCost K) := by
  have hK := D.K_pos
  have h1 := D.one
  have hη := D.size.1
  have hKη := D.size_mul.1
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨⟨-,-,h₃,h₄,-⟩,-⟩ := sum_terms (D.bounds v θ).ordinary
  have e₁ := (D.face v θ).dchi_square (D.bounds v θ) t.property hϑ
  have e₂ := (D.face v θ).tensor_square (D.bounds v θ) t.property
    (screen_tensor (kappa_screen D.phase) hθ) h₄
  have e₃ := (D.face v θ).tensor_square (D.bounds v θ) t.property
    (screen_tensor (zeta_screen D.phase) hθ) h₃
  have e₄ : Sized 2 (fun y => ‖(D.cut v θ t).Γ y‖) (K*η) := by
    refine ⟨?_,hKη,D.rotation_square v θ t⟩
    exact ((contDiff_piLp 2).mpr (D.plane v θ t).gamma_regular).continuous.norm
  refine ⟨(D.sheet v θ t).velocity_regular _ a,fun y => ?_,?_⟩
  · refine (D.velocity_le v θ t hϑ a y).trans ?_
    rw [velocityCost]
    nlinarith
  · have h₅ := ((e₁.of_le (c := 2) (g := fun y => 2 * D.mag θ (fun p =>
      two (D.phase.dchi p θ (direction θ ϑ))) ((D.face v θ).Φ (t.val,y))) zero_le_two
        (continuous_const.mul e₁.continuous) fun y => by rw [abs_mul,abs_two]).add
      ((e₂.add e₃ one_le_two).of_le (c := 2*K) (g := fun y => 2*K*(D.mag θ (fun p =>
        AngularGeometry.one (D.phase.jet p θ).kappa) ((D.face v θ).Φ (t.val,y)) +
          D.mag θ (fun p => AngularGeometry.one (D.phase.jet p θ).zeta)
            ((D.face v θ).Φ (t.val,y)))) (by positivity)
        (continuous_const.mul (e₂.continuous.add e₃.continuous)) fun y => by
          rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*K)]) one_le_two).add
      (e₄.of_le (c := 2*K) (g := fun y => 2*K*‖(D.cut v θ t).Γ y‖) (by positivity)
        (continuous_const.mul e₄.continuous) fun y => by
          rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*K)]) one_le_two
    refine (eLpNorm_mono_real fun y => ?_).trans (h₅.bound.trans (ENNReal.ofReal_le_ofReal ?_))
    · exact (D.sheet v θ t).velocity_slope _ y
        (fun w => ((D.plane v θ t).bounds_two y w).2) (fun b => D.velocity_le v θ t hϑ b y) a
    · rw [velocityCost]
      have h₆ : K*η ≤ K := mul_le_of_le_one_right hK.le D.size.2
      nlinarith

end Prepared

end Curvature.Optical.MassiveShear
