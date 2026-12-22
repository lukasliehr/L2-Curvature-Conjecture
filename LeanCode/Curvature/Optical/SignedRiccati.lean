import Curvature.Optical.Negative
import Curvature.Geometry.NullRiccati

/-!
# Riccati identities for a negative-time optical phase

Lemma 75.44, `st:fd109-2:signed-riccati`. The positive-time phase
is `-U`, with exactly the same generator, screen and connection.
The curvature acts in the fourth slot of the lowered tensor.
-/

open Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Negative

open NormalFoliation

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

abbrev alpha := f.phase.alpha
abbrev chiHat := f.phase.chiHat
abbrev chiSquare := f.phase.chiSquare

theorem alpha_apply (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.alpha p) x y = a.smooth.four p (f.L p) x.val (f.L p) y.val := by
  letI := tangent_finite A p
  rw [alpha,f.phase.alpha_apply,Screen.proj_eq _ x.property,Screen.proj_eq _ y.property]

/-- The projected extension of χ is already a screen form. The
coefficient of the screen metric is one half of its trace. -/
theorem chiHat_eq (hp : p ∈ O) :
    f.chiHat p = f.chi p - (f.tau p / 2) • f.screen.gamma p := by
  rw [chiHat,Phase.chiHat,ScreenField.traceFree,Pi.sub_apply,Pi.smul_apply',
    (f.phase.isForm_chi (finBasis ℝ _)).2 p hp,f.dimension_four]
  have he : (((4-2:ℕ):ℝ)⁻¹ * f.tau p) = f.tau p / 2 := by norm_num; ring
  exact congrArg (fun r : ℝ => f.chi p - r • f.screen.gamma p) he

theorem chiHat_apply (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.chiHat p) x y =
      bilinear (f.chi p) x y - (f.tau p / 2) * (f.screen.fibre p).gamma x y := by
  letI := tangent_finite A p
  have he : bilinear (f.screen.gamma p) x y = (f.screen.fibre p).gamma x y := by
    rw [f.screen.gamma_apply,Screen.proj_eq _ x.property,Screen.proj_eq _ y.property]
    rfl
  rw [f.chiHat_eq hp,← he]
  simp only [bilinear_apply,value,map_sub,map_smul,smul_eq_mul]

variable {e : Basis κ ℝ (f.screen.fibre p).plane}

theorem chiSquare_apply (hp : p ∈ O) (he : Observer.OrthoFrame (f.screen.fibre p).gamma e)
    (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.chiSquare p) x y =
      ∑ i, bilinear (f.chi p) x (e i) * bilinear (f.chi p) (e i) y :=
  (f.phase.screen_sums hp he).2.1 x y

theorem chiHat_normSq (hp : p ∈ O) (he : Observer.OrthoFrame (f.screen.fibre p).gamma e) :
    letI := tangent_finite A p
    f.screen.normSq f.chiHat p = ∑ i, ∑ j, bilinear (f.chiHat p) (e i) (e j) ^ 2 :=
  letI := tangent_finite A p
  (f.screen.validAt hp).normSq_sum he _

theorem chiHat_sq (hp : p ∈ O) :
    f.screenNorm f.chiHat p ^ 2 = f.screen.normSq f.chiHat p := by
  letI := tangent_finite A p
  obtain ⟨b,hb⟩ := (f.screen.validAt hp).ortho
  apply Real.sq_sqrt
  rw [f.chiHat_normSq hp hb]
  positivity

/-- Tensor form, with the squared length expressed by the smooth
screen pairing so it may be differentiated along the other generator. -/
theorem signed_riccati (b : Basis ι ℝ (ℝ × E)) (hp : p ∈ O) :
    f.screen.derivative b f.L f.chi p = -f.chiSquare p - f.d p • f.chi p - f.alpha p ∧
    act f.L f.tau p = -(f.tau p)^2 / 2 - f.screen.normSq f.chiHat p - f.d p * f.tau p := by
  have hv : a.smooth.ricciValue p (f.L p) (f.L p) = 0 := by
    rw [SmoothMetric.ricciValue,f.vacuum p]
    rfl
  refine ⟨(f.phase.null_riccati b hp).2.2.1,?_⟩
  have h := (f.phase.raychaudhuri b hp f.dimension_four hv).1
  change act f.L f.tau p + 1/2 * (f.tau p)^2 =
    -f.screen.normSq f.chiHat p - f.d p * f.tau p at h
  linarith only [h]

/-- Evaluation in any orthonormal screen frame. The adjacent slots
are contracted, leaving the two displayed arguments free. -/
theorem signed_riccati_apply (b : Basis ι ℝ (ℝ × E)) (hp : p ∈ O)
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.screen.derivative b f.L f.chi p) x y =
      -(∑ i, bilinear (f.chi p) x (e i) * bilinear (f.chi p) (e i) y) -
        f.d p * bilinear (f.chi p) x y - a.smooth.four p (f.L p) x.val (f.L p) y.val ∧
    act f.L f.tau p = -(f.tau p)^2 / 2 - f.screenNorm f.chiHat p ^ 2 - f.d p * f.tau p := by
  letI := tangent_finite A p
  obtain ⟨hχ,hτ⟩ := f.signed_riccati b hp
  refine ⟨?_,by rw [f.chiHat_sq hp]; exact hτ⟩
  rw [hχ,← f.chiSquare_apply hp he x y,← f.alpha_apply x y]
  simp only [bilinear_apply,value,map_sub,map_neg,map_smul,smul_eq_mul]

end Curvature.Optical.Negative
