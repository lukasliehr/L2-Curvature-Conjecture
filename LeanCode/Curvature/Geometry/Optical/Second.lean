import Curvature.Geometry.Optical.Bundle
import Curvature.Geometry.CurvatureTensor

/-!
# Screen second forms and the curvature term

For st:geometry:optical-def, both free slots are projected. For a second
form defined by differentiating a vector field, its left dual and square
are expressed by the projected vector derivative.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open Tensor

private theorem insert_tidal {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (F : Tensor V 0 4) (L x y : V) :
    bilinear (Tensor.insert 1 L (Tensor.insert 0 L F)) x y = value F ![L,x,L,y] := by
  rw [bilinear_apply]
  induction F using Tensor.induction (finBasis ℝ V) with
  | zero => simp [value]
  | add a b ha hb => simp only [value, map_add] at *; rw [ha,hb]
  | smul c a ha => simp only [value, map_smul] at *; rw [ha]
  | elem u a =>
    simp only [value, insert_elementary, map_smul, smul_eq_mul, evaluate_elementary,
      Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty, one_mul, Fin.prod_univ_four,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    change a 0 L * (a 2 L * (a 1 x * a 3 y)) = a 0 L * a 1 x * a 2 L * a 3 y
    ring

namespace ScreenField

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {F : Field E M 0 2} {Z : TangentField E M} {p : M}

local notation "I" => 𝓘(ℝ,E)

def gamma : Field E M 0 2 := s.projectForm (ofFormField g)

theorem gamma_apply (p : M) (x y : TangentSpace I p) :
    letI := tangent_finite I p
    bilinear (s.gamma p) x y = g p ((s.fibre p).proj x) ((s.fibre p).proj y) :=
  letI := tangent_finite I p
  (s.fibre p).metric_apply x y

theorem isForm_gamma (b : Basis ι ℝ E) : s.IsForm b s.gamma :=
  s.isForm_project (regular_mono (smooth_metric hg b) (subset_univ U))

def trace (F : Field E M 0 2) (p : M) :=
  metricPair (hg.flat p) 0 2 (s.projectForm F p) (s.gamma p)

def traceFree (F : Field E M 0 2) : Field E M 0 2 :=
  s.projectForm F - (fun x => ((finrank ℝ E - 2 : ℕ) : ℝ)⁻¹ * s.trace F x) • s.gamma

theorem trace_eq (F : Field E M 0 2) (p : M) :
    letI := tangent_finite I p
    s.trace F p = (s.fibre p).trace (F p) := rfl

theorem traceFree_eq (F : Field E M 0 2) (p : M) :
    letI := tangent_finite I p
    s.traceFree F p = (s.fibre p).traceFree (F p) := by
  letI := tangent_finite I p
  rw [Screen.traceFree, tangent_finrank («I» := I) p, smul_smul]
  rfl

theorem smooth_trace (hF : RegularOn b ∞ F U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (s.trace F) U :=
  smooth_metricPair_on hg s.isOpen (s.smooth_projectForm hF) (s.isForm_gamma b).1

theorem isForm_traceFree (hF : RegularOn b ∞ F U) : s.IsForm b (s.traceFree F) := by
  let c := fun x => ((finrank ℝ E - 2 : ℕ) : ℝ)⁻¹ * s.trace F x
  have hc : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ c U := contMDiffOn_const.mul (s.smooth_trace hF)
  refine ⟨?_, fun p hp => ?_⟩
  · apply regular_of_values b s.isOpen
    intro W ho hw X hX
    have H := (smooth_value ho (regular_mono (s.smooth_projectForm hF) hw) hX).sub
      ((hc.mono hw).mul (smooth_value ho (regular_mono (s.isForm_gamma b).1 hw) hX))
    exact H.congr (by intro p _; simp only [traceFree, value, Pi.sub_apply, Pi.smul_apply',
      map_sub, map_smul, smul_eq_mul, Pi.mul_apply, c])
  · letI := tangent_finite I p
    change (s.fibre p).projectForm 2 (s.projectForm F p - c p • s.gamma p) =
      s.projectForm F p - c p • s.gamma p
    rw [map_sub, map_smul]
    exact congrArg₂ (· - ·) ((s.isForm_project hF).2 p hp)
      (congrArg (c p • ·) ((s.isForm_gamma b).2 p hp))

/-- The extension of g(D_X Z,Y) from the screen. -/
def second (Z : TangentField E M) : Field E M 0 2 :=
  s.projectForm (ofFormField (fun p => (g p).comp (hg.vectorDerivative Z p)))

theorem second_apply (Z : TangentField E M) (p : M) (x y : TangentSpace I p) :
    letI := tangent_finite I p
    bilinear (s.second Z p) x y =
      g p (hg.vectorDerivative Z p ((s.fibre p).proj x)) ((s.fibre p).proj y) := by
  letI := tangent_finite I p
  rw [bilinear_apply, second, projectForm_value, ofFormField, value_bilinear]
  rfl

theorem isForm_second (b : Basis ι ℝ E) (hZ : SmoothOn Z U) : s.IsForm b (s.second Z) := by
  apply s.isForm_project
  apply regular_of_values b s.isOpen
  intro W ho hw X hX
  refine (smooth_pair hg ho (hg.cov_smooth ho (hX 0) (hZ.mono hw)) (hX 1)).congr ?_
  intro p _
  letI := tangent_finite I p
  rw [ofFormField, value_bilinear]
  rfl

theorem second_sharp (Z : TangentField E M) (hp : p ∈ U) (x : TangentSpace I p) :
    letI := tangent_finite I p
    (s.fibre p).sharpLeft (s.second Z p) x =
      (s.fibre p).proj (hg.vectorDerivative Z p ((s.fibre p).proj x)) := by
  letI := tangent_finite I p
  have H := s.validAt hp
  let u := hg.vectorDerivative Z p ((s.fibre p).proj x)
  let v : (s.fibre p).plane := ⟨_, H.sharpLeft_mem (s.second Z p) x⟩
  have hv : v = H.project u := by
    apply H.screenFlat.injective
    ext y
    rw [H.screenFlat_apply, H.screenFlat_apply, Screen.gamma_apply, Screen.gamma_apply,
      H.project_coe, Screen.proj_pair]
    exact ((s.fibre p).sharpLeft_pair (s.second Z p) x y).trans
      ((s.second_apply Z p x y).trans (by rw [Screen.proj_eq _ y.property]; rfl))
  exact congrArg Subtype.val hv

/-- Curvature with both occurrences of the generator inserted. -/
def tidal (Z : TangentField E M) : Field E M 0 2 :=
  s.projectForm (fun p => Tensor.insert 1 (Z p) (Tensor.insert 0 (Z p) (hg.curvatureTensor p)))

theorem tidal_apply (Z : TangentField E M) (p : M) (x y : TangentSpace I p) :
    letI := tangent_finite I p
    bilinear (s.tidal Z p) x y =
      hg.four p (Z p) ((s.fibre p).proj x) (Z p) ((s.fibre p).proj y) := by
  letI := tangent_finite I p
  rw [bilinear_apply, tidal, projectForm_value, value_two, insert_tidal, value,
    hg.curvatureTensor_apply]
  rfl

theorem isForm_tidal (b : Basis ι ℝ E) (hZ : SmoothOn Z U) : s.IsForm b (s.tidal Z) := by
  apply s.isForm_project
  apply regular_of_values b s.isOpen
  intro W ho hw X hX
  let Y : Fin 4 → TangentField E M := ![Z, X 0, Z, X 1]
  have hY (i) : SmoothOn (Y i) W := by
    fin_cases i
    · exact hZ.mono hw
    · exact hX 0
    · exact hZ.mono hw
    · exact hX 1
  refine (smooth_value ho (regular_mono (hg.smooth_curvatureTensor b) (subset_univ W)) hY).congr ?_
  intro p _
  letI := tangent_finite I p
  rw [value_two, insert_tidal]
  exact congrArg (value (hg.curvatureTensor p)) (by funext i; fin_cases i <;> rfl)

def secondSquare (Z : TangentField E M) : Field E M 0 2 := fun p =>
  letI := tangent_finite I p
  (s.fibre p).square (s.second Z p)

theorem isForm_secondSquare (b : Basis ι ℝ E) (hZ : SmoothOn Z U) :
    s.IsForm b (s.secondSquare Z) := by
  refine ⟨?_, fun p hp => ?_⟩
  · apply regular_of_values b s.isOpen
    intro W ho hw X hX
    let r := s.restrict ho hw
    have h₁ := r.smooth_project (hg.cov_smooth ho (r.smooth_project (hX 0)) (hZ.mono hw))
    refine (smooth_value (X := ![r.project (hg.cov (r.project (X 0)) Z),r.project (X 1)]) ho
      (regular_mono (s.isForm_second b hZ).1 hw) ?_).congr ?_
    · intro i
      fin_cases i
      · exact h₁
      · exact r.smooth_project (hX 1)
    · intro p hp
      letI := tangent_finite I p
      rw [value_two, secondSquare, Screen.square_apply, s.second_sharp Z (hw hp),
        (s.validAt (hw hp)).proj_proj, value_two]
      rfl
  · letI := tangent_finite I p
    exact (s.validAt hp).projectForm_projectForm _

end ScreenField
end Curvature.Optical
