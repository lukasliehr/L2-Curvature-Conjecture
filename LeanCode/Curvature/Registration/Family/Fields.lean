import Curvature.Registration.Family.Fields.Bounds
import Curvature.Registration.ReferenceFaces

/-!
# Analytical fields of a registered comparison family

Field (iii) in `st:fm188-1:family` and the last step of
`st:a2-registered-family:windows`. The two lapse and connection
estimates use the family constant. The spectral and error bounds
keep the original constant. Each entry uses the supplied spectral
coefficient, the original branch choice and the terminal time mask.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Family

open Harmonic (X)
open Angular (Sphere)
local notation "A" => 𝓡∂ 4
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)
variable {M η C' : ℝ} (W : SignedWitness true M η)

structure Fields (C' : ℝ) : Prop where
  constant : 1 ≤ C'
  acceleration : eLpNorm W.R.logLength ⊤ W.R.dV ≤ ENNReal.ofReal (C' * η)
  mixed : W.R.mixedPair ≤ ENNReal.ofReal (C' * η)
  remainder : W.R.remainder ≤ ENNReal.ofReal (M * η^2)
  budget : (∑ i, ∑ j, ∑ k, (W.atoms.coeff i j k).c.budget) ≤ ENNReal.ofReal (M * η)
  spectral : ∃ P : Cartan.PhaseFamily W.R.cartan C' W.sources.ν, W.sources.Retains P ∧
    ∀ i j k, P.Represents b₄ (W.atoms.coeff i j k).c W.R.J.carrier
      (fun p => W.R.potential.B i p j k)

theorem fields (hM : 1 ≤ M) (hη : η ∈ Ioc (0:ℝ) 1) : Fields W (6*M) := by
  have hc : 1 ≤ 6*M := by linarith
  have hs : Real.sqrt M ≤ 6*M :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hb (i : Fin 2) (θ : Sphere) (p : W.R.M) :
      (W.phases i).b θ p ∈ Icc (6*M)⁻¹ (6*M) :=
    (W.bounds.phase i).phase_bound hM hs θ p
  refine ⟨hc,W.bounds.log_essential.trans ?_,W.bounds.mixedPair_le.trans ?_,
    W.bounds.remainder,W.atoms.budget,W.sources.family hc hb,W.sources.retains hc hb,
    fun i j k => (W.atoms.coeff i j k).represented hc hb (W.atoms.represents i j k)⟩
  · rw [← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hη.1.le)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hη.1.le)

namespace Fields

variable {W} (h : Fields W C')

def family : Cartan.PhaseFamily W.R.cartan C' W.sources.ν := h.spectral.choose

theorem retains : W.sources.Retains h.family := h.spectral.choose_spec.1

theorem represents (i : Spatial) (j k : Slot) :
    h.family.Represents b₄ (W.atoms.coeff i j k).c W.R.J.carrier
      (fun p => W.R.potential.B i p j k) := h.spectral.choose_spec.2 i j k

theorem cut (γ : W.sources.Γ) : h.family.cut γ = Icc (-1) (W.sources.birth γ).val :=
  (h.retains.cut_eq W.sources γ).trans (W.sources.terminal_cut γ)

theorem atom_zero (γ : W.sources.Γ) (θ : Sphere) (i : Slot) (q : ℝ → ℂ) (p : W.R.M)
    (hp : W.R.τ p ∉ Ioo (-1) (W.sources.birth γ).val) :
    h.family.atom γ θ i q p = 0 :=
  h.family.atom_zero γ θ i q (by rw [h.cut,interior_Icc]; exact hp)

theorem face (γ : W.sources.Γ) (θ : Sphere) (v : ℝ) :
    (h.family.faceMeasure γ θ v).map Subtype.val =
      (W.sources.faceMeasure γ θ v).map Subtype.val ∧
    h.family.faceMeasure γ θ v {p | W.R.τ p.val ∉ Ioo (-1) (W.sources.birth γ).val} = 0 := by
  refine ⟨h.retains.face_measure γ θ v,?_⟩
  simpa only [h.cut,interior_Icc] using h.family.face_ends γ θ v

theorem cut_coarea (γ : W.sources.Γ) (θ : Sphere) {f : W.R.M → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (h.family.faceIntegral γ θ f) ∧
    (∫⁻ p in W.R.τ ⁻¹' Ioo (-1) (W.sources.birth γ).val, f p ∂W.R.dV) =
      ∫⁻ v : ℝ, h.family.faceIntegral γ θ f v := by
  obtain ⟨hm,he⟩ := h.family.cut_coarea γ θ b₄ hf
  have hh := (W.sources.phase γ).volume_ends θ (h.family.cut_ord γ)
  rw [h.cut,interior_Icc] at hh
  rw [h.cut] at he
  exact ⟨hm,by rw [← hh]; exact he⟩

end Fields

/-- The timelike coordinate line is normal to every spatial column,
including at both caps. This is the vanishing shift condition. -/
theorem normal_chart (s : W.R.J) (x : X) :
    let p := W.R.Y (s.val,x)
    W.R.frame s.val x (1,0) = W.R.n p • W.R.T p ∧
    W.R.C.orientation.future p (W.R.frame s.val x (1,0)) ∧
    ∀ v, W.R.g p (W.R.frame s.val x (1,0)) (W.R.frame s.val x (0,v)) = 0 := by
  intro p
  have he : W.R.frame s.val x (1,0) = W.R.n p • W.R.T p := Scalar.frame_time
  rw [he]
  refine ⟨rfl,?_,fun v => ?_⟩
  · have hn := lapse_pos (W.R.C.timelike p)
    have ht := W.R.slab.slab.normal_future p
    rw [W.R.slab.future_iff,Timelike,map_smul (W.R.g p),smul_apply,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,smul_eq_mul]
    exact ⟨mul_neg_of_pos_of_neg hn (mul_neg_of_pos_of_neg hn ht.1),
      mul_neg_of_pos_of_neg hn ht.2⟩
  · rw [map_smul (W.R.g p),smul_apply,W.R.frame_normal,smul_zero]

end Curvature.Registration.Family
