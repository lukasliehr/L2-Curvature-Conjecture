import Curvature.Alignment.GraphTrace
import Curvature.Fourier.Normalization
import Curvature.Initial.PacketSobolev.Fourier
import Curvature.Optical.InitialCap.Slopes
import Curvature.Optical.InitialCap.Tame
import Curvature.Parabolic.Fourier.Components.Physical
import Curvature.Sharp.Interpolation.Real

/-!
# Restriction of ambient arrays to the cap sections

For step 1 of Lemma `st:fd096-3:expansion`. A continuous array with finite `H¹` norm on space is
represented by a real Sobolev class. After the orthogonal change to the axes of a section the
uniform graph trace bounds the half order norm of the classical restriction.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Sobolev (axis Hs classicalGradient)
open Inversion (Seed)
open DiagonalCaps (H1real)
open CutTrace (Weak Positive)
open Alignment (GraphTrace.inclusion GraphTrace.trace GraphTrace.continuous_value
  GraphTrace.half_bound)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite `H¹` norm gives a real Sobolev class with the same norm bound. -/
theorem h1_member {F : Ambient → E} {B : ℝ} (hB : 0 ≤ B) (h : H1real F ≤ ENNReal.ofReal B) :
    ∃ u : Hs.realSpace 1 3 E,
      ⇑(Hs.realPhysical zero_le_one u) =ᵐ[volume] F ∧ ‖u‖ ≤ B := by
  classical
  have hm : MemLp F 2 volume := by
    by_contra hn
    rw [H1real,dif_neg hn] at h
    exact absurd h (not_le.mpr ENNReal.ofReal_lt_top)
  rw [H1real,dif_pos hm] at h
  have hf : (∫⁻ ξ, ENNReal.ofReal ((1+‖ξ‖^2)^(1:ℝ)) *
      ‖Fourier.Normalization.frequency (Sobolev.embedL2 (hm.toLp F)) ξ‖ₑ^2) < ⊤ := by
    rw [← Bounds.Hx_sq]
    exact ENNReal.pow_lt_top (h.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨u,hu⟩ := (Sharp.Interpolation.mem_real_iff zero_le_one (hm.toLp F)).mpr
    ((Fourier.Normalization.weighted_finite zero_le_one _).mp hf)
  refine ⟨u,hu ▸ hm.coeFn_toLp,?_⟩
  have hn := PacketSobolev.unitary zero_le_one u
  rw [hu] at hn
  rw [hn,← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp h

namespace Section
variable {u : Seed} {w : Sphere} {v : ℝ}

theorem X_inclusion (S : Section u w v) (y : Plane) :
    S.X y = Local.iso S.orthogonal (GraphTrace.inclusion S.f y) := by
  change euclideanOperator S.Q _ = euclideanOperator S.Q _
  refine congrArg _ (PiLp.ext fun i => ?_)
  fin_cases i <;> rfl

/-- The restriction of a continuous array of finite `H¹` norm to a section of small slope. -/
theorem restrict (S : Section u w v) (hl : ∀ y, ‖fderiv ℝ S.f y‖ ≤ 1/2) {F : Ambient → E}
    (hF : Continuous F) {B : ℝ} (hB : 0 ≤ B) (h : H1real F ≤ ENNReal.ofReal B) (ℓ : E →L[ℝ] ℝ) :
    Weak (1/2) (fun y => ℓ (F (S.X y))) (3*‖ℓ‖*B) := by
  obtain ⟨q,hq,hn⟩ := h1_member hB h
  let O := Local.iso S.orthogonal
  have hO : ⇑(Hs.realPhysical zero_le_one (Sobolev.Orthogonal.realPull O 1 q)) =ᵐ[volume]
      F ∘ O := by
    rw [Sobolev.Orthogonal.realPhysical_pull]
    exact (Lp.coeFn_compMeasurePreserving _ O.measurePreserving).trans
      (O.measurePreserving.quasiMeasurePreserving.ae_eq_comp hq)
  have hb : eLpNorm (classicalGradient S.f) ⊤ volume ≤ ENNReal.ofReal (1/2) := by
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun y => ?_)
    rw [EntireGraph.norm_gradient]
    exact hl y
  have hΛ : (0:ℝ) ≤ 1/2 := by norm_num
  let t := GraphTrace.trace S.smooth (Sobolev.Orthogonal.realPull O 1 q)
  have hv := GraphTrace.continuous_value S.smooth hΛ hb (hF.comp O.continuous) hO
  have ht : ‖t‖ ≤ 3*B := by
    refine (GraphTrace.half_bound S.smooth hΛ hb _).trans ?_
    rw [LinearIsometry.norm_map]
    linarith
  refine Weak.of_positive (ℓ.continuous.comp (hF.comp S.X_smooth.continuous))
    ⟨hΛ,Parabolic.map (1/2) 2 ℓ t,?_,?_⟩
  · refine ((Parabolic.map (1/2) 2 ℓ).le_opNorm t).trans ?_
    calc _ ≤ ‖ℓ‖ * (3*B) := mul_le_mul (Parabolic.map_norm _ _ _) ht (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  · rw [Parabolic.map_physical]
    refine (ℓ.coeFn_compLpL _).trans ?_
    filter_upwards [hv] with y hy
    rw [hy,S.X_inclusion]
    rfl

end Section

/-- Restriction of a family of smooth arrays with uniform `H¹` bounds. -/
theorem Half.restrict {ι : Type*} {η : ι → ℝ} {u : ι → Seed} {w : ι → Sphere} {v : ι → ℝ}
    (S : ∀ i, Section (u i) (w i) (v i)) (hl : ∀ i y, ‖fderiv ℝ (S i).f y‖ ≤ 1/2)
    {F : ι → Ambient → E} (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hη : ∀ i, 0 ≤ η i) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ i, H1real (F i) ≤ ENNReal.ofReal (K * η i)) :
    Half η (fun i y => F i ((S i).X y)) := by
  refine ⟨fun i => (hF i).comp (S i).X_smooth,fun ℓ => ⟨3*‖ℓ‖*K,by positivity,fun i => ?_⟩⟩
  rw [mul_assoc]
  exact (S i).restrict (hl i) (hF i).continuous (mul_nonneg hK (hη i)) (h i) ℓ

end Curvature.Optical.InitialCap
