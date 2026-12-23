import Curvature.Optical.Buffer.Angular.ExteriorShear
import Curvature.Optical.Buffer.Angular.Fields
import Curvature.Optical.MassiveShear.BlockNorm
import Curvature.Optical.MassiveShear.Estimates.Realize
import Curvature.Optical.MassiveShear.LocalizedFields
import Curvature.Optical.MassiveShear.Prefix.FaceBounds
import Curvature.Optical.MassiveShear.ShearRow

/-!
# The localized family of the angular prefix

For Theorem `st:fd115-2:massive`. The faces of the sharp prefix with the hypotheses 1 to 5, the
optical coordinates and the exterior bounds of the buffer form a prepared family. The localization
has the buffer frame, the output radius and the cutoff of the buffer. The exterior bound of the
unsplit shear follows from the exterior shear estimate, since the removal of the trace is an
orthogonal projection and the envelope is at most a fixed multiple of η.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space)
open Bootstrap.SharpEstimate (Conclusion)
open Buffer (AngularChoices AngularPrefix)
open Exterior (radius enlargedEnvelope)
open PhaseSlab (chiHat)

/-- The trace-free part of the null form is not longer than the null form. -/
theorem hat_le {S : ℝ} {G : Geometry S} {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    G.phase.size q θ (two (chiHat G.phase q θ)) ≤ G.phase.size q θ (two (G.phase.jet q θ).chi) := by
  obtain ⟨e,h,-,-⟩ := exists_pair (P := G.phase) (p := q) (θ := θ) hq (mem_univ θ)
  have hT := (chi_screen G.phase).screen q hq θ (mem_univ θ)
  have h₁ (a b : Fin 2) : chiHat G.phase q θ (e a) (e b) =
      ((G.phase.jet q θ).chi (e a) (e b) + (G.phase.jet q θ).chi (e b) (e a) -
        if a = b then ∑ i, (G.phase.jet q θ).chi (e i) (e i) else 0) / 2 :=
    (congrArg (fun T => T ![e a,e b]) (chiHat_stf (P := G.phase) hq (mem_univ θ))).trans
      (stf_pair hq (mem_univ θ) h hT a b)
  rw [h.size_two hq (mem_univ θ),h.size_two hq (mem_univ θ)]
  refine Real.sqrt_le_sqrt ?_
  simp only [h₁,Fin.sum_univ_two,Fin.isValue,if_true,zero_ne_one,one_ne_zero,if_false]
  nlinarith [sq_nonneg ((G.phase.jet q θ).chi (e 0) (e 0) + (G.phase.jet q θ).chi (e 1) (e 1)),
    sq_nonneg ((G.phase.jet q θ).chi (e 0) (e 1) - (G.phase.jet q θ).chi (e 1) (e 0))]

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : AngularChoices p₀} {S h η : ℝ}

/-- The unsplit shear outside the output radius, with one constant for all prefixes. -/
theorem hat_exterior (P : AngularChoices p₀) : ∃ Cₑ : ℝ, 1 ≤ Cₑ ∧
    ∀ {S h η : ℝ} (D : AngularPrefix P S h η), ∀ t ∈ Icc 0 S, ∀ x, P.R ≤ ‖x‖ → ∀ θ,
      (base D).mag θ (fun q => two (chiHat (base D).phase q θ)) (t,x) ≤ Cₑ * η := by
  obtain ⟨M,hM,H⟩ := Buffer.PreparedBuffer.exterior_shear P.toPreparation
  refine ⟨max 1 (M * P.envelopeConst),le_max_left _ _,fun {S h η} D t ht x hx θ => ?_⟩
  have hη : 0 ≤ η := D.size.1.le
  obtain ⟨j,hj,hx'⟩ := Exterior.LapseSize.dyadic_cover (j₀ := P.jR) hx
  have hR : P.R ≤ radius j := pow_le_pow_right₀ one_le_two hj
  have h₁ := (H D.buffer).1 j hR t ht x hx' θ
  have h₂ : enlargedEnvelope η D.buffer.e j ≤ P.envelopeConst * η := by
    obtain ⟨hm,hn⟩ := D.fields.2.2.2.1
    exact ((le_abs_self _).trans
      (lp.norm_apply_le_norm two_ne_zero (⟨D.envelope,hm⟩ : lp (fun _ : ℕ => ℝ) 2) j)).trans hn
  have h₃ : radius j ^ (-(3/2:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ one_le_two) (by norm_num)
  have h₄ : 0 ≤ radius j ^ (-(3/2:ℝ)) := Real.rpow_nonneg (Exterior.radius_pos j).le _
  have hT := (chi_screen (base D).phase).screen (t,x) ht θ (mem_univ θ)
  have h₅ : (base D).phase.size (t,x) θ (two ((base D).phase.jet (t,x) θ).chi) =
      PhaseSlab.size D.buffer.slab (t,x) (two (D.buffer.phase.jet (t,x) θ).chi) :=
    (spatialLength_screen (G := base D) D.buffer.frame (p := (t,x)) ht hT).symm.trans
      (spatialLength_size (G := base D) D.buffer.frame (p := (t,x)) ht (screen_zero ht hT))
  have h₆ : 0 ≤ P.envelopeConst * η :=
    (norm_nonneg _).trans D.fields.2.2.2.1.choose_spec
  calc _ ≤ (base D).phase.size (t,x) θ (two ((base D).phase.jet (t,x) θ).chi) := hat_le ht θ
    _ ≤ M * radius j ^ (-(3/2:ℝ)) * enlargedEnvelope η D.buffer.e j := h₅.trans_le h₁
    _ ≤ M * radius j ^ (-(3/2:ℝ)) * (P.envelopeConst * η) :=
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg hM.le h₄)
    _ ≤ M * 1 * (P.envelopeConst * η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hM.le) h₆
    _ = M * P.envelopeConst * η := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hη

section Family

variable (D : AngularPrefix P S h η) {hs ηs B Cₑ : ℝ}
    (Hs : Conclusion P.cutoff P.profiles P.Ks hs ηs B) (hh : h ≤ hs) (hη : η ≤ ηs)
    (T : Thresholds (faceConst P B)) (hc : h + η ≤ T.c)

/-- The prepared family of the faces of the sharp prefix. -/
def prepared : Prepared (faceConst P B) T P.profiles S h η where
  toGeometry := base D
  one := one_le_two.trans (faceConst_ge P Hs.bound.le).1
  ray := ⟨D.chart.1,(D.chart.2.trans (min_le_right _ _)).trans (by norm_num)⟩
  size := ⟨D.size.1.le,D.size.2⟩
  small := le_min hc (hc.trans T.le)
  coordinates := coordinates D.buffer.toBufferSlab _ D.buffer.charts
  exterior := exterior D.buffer _
  face := prefixFace D (small_of_sharp D Hs hh hη)
  bounds v θ := face_bounds D Hs hh hη _ v θ (hc.trans T.le)

variable (hC : 1 ≤ Cₑ) (hχ : ∀ t ∈ Icc 0 S, ∀ x, P.R ≤ ‖x‖ → ∀ θ,
  (base D).mag θ (fun q => two (chiHat (base D).phase q θ)) (t,x) ≤ Cₑ * η)

/-- The localization with the frame, the output radius and the cutoff of the buffer. -/
def localized : Localized T P.profiles P.step S h η P.par.Λ 2 P.I₀ (2*√2) P.R Cₑ :=
  (prepared D Hs hh hη T hc).localize P.step (comparison D.buffer.toBufferSlab _) D.buffer.charts
    (D.buffer.aligned.mono (by norm_num)) D.buffer.frame D.buffer.input.one_le_C D.buffer.total_le
      D.buffer.input.one_le_R hC hχ

/-- The localization has the slab, the phase, the frame and the cutoff of the buffer. -/
theorem localized_buffer : (localized D Hs hh hη T hc hC hχ).buffer = D.buffer.input := rfl

/-- The faces have the graph charts of the sharp prefix. -/
theorem localized_chart (v : ℝ) (θ : Sphere) :
    ((localized D Hs hh hη T hc hC hχ).face v θ).x = (branch D θ).face (-v) := rfl

end Family

/-- The part of `st:fd115-2:massive` without the localized shear estimates. The constants and the
thresholds are chosen before the slab, the sizes and the prefix. -/
theorem localization (P : AngularChoices p₀) {hs ηs B : ℝ}
    (Hs : Conclusion P.cutoff P.profiles P.Ks hs ηs B) :
    ∃ (K Cₑ hm ηm : ℝ) (T : Thresholds K), 1 ≤ K ∧ 1 ≤ Cₑ ∧ 0 < hm ∧ 0 < ηm ∧
      ∀ {S h η : ℝ} (D : AngularPrefix P S h η), h ≤ min hs hm → η ≤ min ηs ηm →
        ∃ L : Localized T P.profiles P.step S h η P.par.Λ 2 P.I₀ (2*√2) P.R Cₑ,
          L.toGeometry = base D ∧ L.buffer = D.buffer.input ∧
            ∀ v θ, (L.face v θ).x = (branch D θ).face (-v) := by
  have k₁ := one_le_two.trans (faceConst_ge P Hs.bound.le).1
  obtain ⟨T⟩ := Thresholds.exists P.cutoff k₁
  obtain ⟨Cₑ,hC,hχ⟩ := hat_exterior P
  have hT := half_pos T.pos
  refine ⟨faceConst P B,Cₑ,T.c/2,min 1 (T.c/2),T,k₁,hC,hT,lt_min one_pos hT,
    fun {S h η} D hh hη => ?_⟩
  have hc : h + η ≤ T.c := by
    have h₁ := hh.trans (min_le_right _ _)
    have h₂ := (hη.trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  exact ⟨localized D Hs (hh.trans (min_le_left _ _)) (hη.trans (min_le_left _ _)) T hc hC (hχ D),
    rfl,rfl,fun _ _ => rfl⟩

end Curvature.Optical.MassiveShear.Prefix
