import Curvature.TransportCap.Lengths

/-!
# The null second form in the spatial slots

For Definition `st:fm139-1:transport-data` and Lemma `st:fd139-1:weights`. The null second form is
symmetric and extended by zero on `N`. With the length of the spatial tensors one has
`|χ|² = |χ̂|² + τ²/2` and `Lτ = -τ²/2 - |χ̂|² - dτ`. The increments of `τ` in the angle are bounded
by those of `χ`, since `τ` is the spatial trace of the extension.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TransportCap

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {p : ℝ × M} {θ ϑ : A}

/-- The null second form in the spatial slots, with zero extension on `N`. -/
def chiSlots (p : ℝ × M) (θ : A) : Tensor.ComplexTensor E 0 2 := spatial (P.jet p θ).chi

/-- The trace-free part of the null second form in the spatial slots. -/
def hatSlots (p : ℝ × M) (θ : A) : Tensor.ComplexTensor E 0 2 := spatial (chiHat P p θ)

/-- The metric of the screen in the spatial slots, with zero extension on `N`. -/
def screenSlots (p : ℝ × M) (θ : A) : Tensor.ComplexTensor E 0 2 := spatial (P.jet p θ).gamma

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem spatial_smul (c : ℝ) (F : Form (ℝ × E)) : spatial (c • F) = c • spatial F := by
  let b := finBasis ℝ E
  refine Prod.ext ((Tensor.components b 0 2).injective (funext fun I => ?_)) (smul_zero _).symm
  change _ = Tensor.components b 0 2 (c • _) I
  rw [map_smul,Pi.smul_apply]
  simp only [spatial]
  rw [show I = (I.1,I.2) from rfl,Tensor.components_eq_evaluate,Tensor.components_eq_evaluate,
    Tensor.ofBilinear_apply,Tensor.ofBilinear_apply]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem chiSlots_split (p : ℝ × M) (θ : A) :
    chiSlots P p θ = hatSlots P p θ + (tau P p θ / 2) • screenSlots P p θ := by
  rw [hatSlots,chiHat,spatial_sub,spatial_smul,chiSlots,screenSlots]
  exact (sub_add_cancel _ _).symm

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

theorem gamma_left (X Y : ℝ × E) : (P.jet p θ).gamma (P.proj p θ X) Y = (P.jet p θ).gamma X Y := by
  rw [Jet.gamma_apply,Jet.gamma_apply]
  exact congrArg (fun Z => (P.jet p θ).g Z _) ((P.laws hp hθ).proj_proj X)

theorem gamma_right (X Y : ℝ × E) : (P.jet p θ).gamma X (P.proj p θ Y) = (P.jet p θ).gamma X Y := by
  rw [Jet.gamma_apply,Jet.gamma_apply]
  exact congrArg (fun Z => (P.jet p θ).g _ Z) ((P.laws hp hθ).proj_proj Y)

/-- The extension of the null second form is symmetric. -/
theorem chi_symmetric (X Y : ℝ × E) : (P.jet p θ).chi X Y = (P.jet p θ).chi Y X :=
  (P.laws hp hθ).chi_symm X Y

/-- The extension of the null second form is zero on `N`. -/
theorem chi_normal (X : ℝ × E) : (P.jet p θ).chi (P.N p θ) X = 0 := by
  have hN : P.proj p θ (P.N p θ) = 0 := (P.laws hp hθ).proj_N
  have h : (P.jet p θ).chi (P.proj p θ (P.N p θ)) X = (P.jet p θ).chi (P.N p θ) X :=
    (P.laws hp hθ).chi_proj_left _ _
  rw [← h,hN,map_zero,zero_apply]

theorem chi_T : (P.jet p θ).chi (D.T p) = 0 := by
  have hT : P.proj p θ (D.T p) = 0 := (P.laws hp hθ).proj_T
  refine ContinuousLinearMap.ext fun X => ?_
  have h : (P.jet p θ).chi (P.proj p θ (D.T p)) X = (P.jet p θ).chi (D.T p) X :=
    (P.laws hp hθ).chi_proj_left _ _
  rw [← h,hT,map_zero]

/-- The extension of the screen metric has length `√2`. -/
theorem screenSlots_length : tensorLength D p (screenSlots P p θ) = √2 := by
  obtain ⟨e,he⟩ := Optical.PhaseSlab.exists_frame P hp hθ
  have h := screen_length hp hθ he (F := (P.jet p θ).gamma) (gamma_left P hp hθ)
    (gamma_right P hp hθ)
  have hg (B C : Fin 2) : (P.jet p θ).gamma (e B) (e C) = if B = C then 1 else 0 := by
    rw [Jet.gamma_apply]
    change D.metric p (P.proj p θ (e B)) (P.proj p θ (e C)) = _
    rw [proj_of_mem P (he.mem B),proj_of_mem P (he.mem C),he.ortho]
  rw [← Real.sqrt_sq (length_nonneg (D := D) (p := p) (screenSlots P p θ)),screenSlots,h]
  congr 1
  simp only [hg,Fin.sum_univ_two]
  norm_num

/-- `|χ|² = |χ̂|² + τ²/2`. -/
theorem chi_square : tensorLength D p (chiSlots P p θ) ^ 2 =
    tensorLength D p (hatSlots P p θ) ^ 2 + tau P p θ ^ 2 / 2 := by
  obtain ⟨e,he⟩ := Optical.PhaseSlab.exists_frame P hp hθ
  have hl := P.laws hp hθ
  have h1 := screen_length hp hθ he (F := (P.jet p θ).chi) hl.chi_proj_left hl.chi_proj_right
  have h2 := screen_length hp hθ he (F := chiHat P p θ)
    (fun X Y => by
      have h : (P.jet p θ).chi (P.proj p θ X) Y = (P.jet p θ).chi X Y := hl.chi_proj_left X Y
      simp only [chiHat,sub_apply,smul_apply,gamma_left P hp hθ,h])
    (fun X Y => by
      have h : (P.jet p θ).chi X (P.proj p θ Y) = (P.jet p θ).chi X Y := hl.chi_proj_right X Y
      simp only [chiHat,sub_apply,smul_apply,gamma_right P hp hθ,h])
  have h3 := trace_square (P := P) hp hθ he
  have h4 : trace (D.metric p) (D.mul p (P.jet p θ).chi (P.jet p θ).chi) =
      ∑ B, ∑ C, (P.jet p θ).chi (e B) (e C) ^ 2 := trace_frame hp hθ he
  rw [chiSlots,hatSlots,h1,h2,← h4,h3]
  ring

/-- The transport identity `Lτ = -τ²/2 - |χ̂|² - dτ` with the spatial length. -/
theorem expansion_transport (hv : D.Vacuum) : diff J (fun p => tau P p θ) p (P.L p θ) =
    -(tau P p θ ^ 2 / 2) - tensorLength D p (hatSlots P p θ) ^ 2 -
      (P.jet p θ).d * tau P p θ := by
  obtain ⟨e,he⟩ := Optical.PhaseSlab.exists_frame P hp hθ
  have h := chi_square P hp hθ
  have h3 := trace_square (P := P) hp hθ he
  have h4 := screen_length hp hθ he (F := (P.jet p θ).chi) (P.laws hp hθ).chi_proj_left
    (P.laws hp hθ).chi_proj_right
  rw [tau_transport hv hp hθ he]
  rw [chiSlots,h4,← trace_frame hp hθ he,h3] at h
  linarith

omit hθ in
/-- The increments of the null expansion are bounded by those of the null second form. -/
theorem tau_increment (hθ : θ ∈ O) (hϑ : ϑ ∈ O) : |tau P p θ - tau P p ϑ| ≤
    √3 * tensorLength D p (chiSlots P p θ - chiSlots P p ϑ) := by
  have h0 : ((P.jet p θ).chi - (P.jet p ϑ).chi) (D.T p) = 0 := by
    rw [sub_apply,chi_T P hp hθ,chi_T P hp hϑ,sub_zero]
  have h1 := trace_length hp h0
  rw [spatial_sub] at h1
  refine le_of_eq_of_le (congrArg _ ?_) h1
  simp only [tau,trace,sub_apply,Finset.sum_sub_distrib]

theorem tau_length : |tau P p θ| ≤ √3 * tensorLength D p (chiSlots P p θ) :=
  trace_length hp (chi_T P hp hθ)

end Curvature.TransportCap
