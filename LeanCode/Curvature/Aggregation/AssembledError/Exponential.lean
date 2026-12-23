import Curvature.Aggregation.AssembledError.BoxParam

/-!
# The wave operator of an exponential

For `st:fm147-1:classical-moment`. For a real function v and `E = e^{ilv}b` the first two partial
derivatives are `ilE v_a` and `E(il v_{ab} - l²v_a v_b)`. The trace with the inverse metric and the
Christoffel symbols gives `□E = E(il□v - l²𝐠⁻¹(dv,dv))`, also at the caps.
-/

open Filter Manifold Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Chart (Form gram)
open NormalFoliation.OrientedVolume (timeFirst)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.ClosedData (coords)
open Optical.Slab (coord side)
open Optical.SlabCalculus (Regular box chartFrame fderivWithin_region first metricTrace ofNormal
  region region_unique repr_inverse second)

/-- The trace of a square with the inverse of a symmetric form. -/
theorem trace_square {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι] {B : Form V} (hB : B.IsInvertible) (hs : ∀ X Y, B X Y = B Y X)
    (b : Basis ι ℝ V) (α : V →L[ℝ] ℝ) :
    ∑ a, ∑ c, (gram B b)⁻¹ a c * (α (b a) * α (b c)) = α (B.inverse α) := by
  conv_rhs => rw [← b.sum_repr (B.inverse α),map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,smul_eq_mul,repr_inverse hB hs,Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The function `s ↦ e^{ils}b`. -/
def phaseExp (l : ℝ) (b : ℂ) (s : ℝ) : ℂ := Complex.exp (Complex.I * ((l * s : ℝ) : ℂ)) * b

theorem phaseExp_deriv (l : ℝ) (b : ℂ) (s : ℝ) :
    HasDerivAt (phaseExp l b) (Complex.I * l * phaseExp l b s) s := by
  have h : HasDerivAt (fun s : ℝ => Complex.I * ((l * s : ℝ) : ℂ)) (Complex.I * l) s := by
    have := (((hasDerivAt_id' s).const_mul l).ofReal_comp).const_mul Complex.I
    simpa using this
  refine (h.cexp.mul_const b).congr_deriv ?_
  rw [phaseExp]
  ring

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {v : ℝ × M → ℝ} {χ : OpenPartialHomeomorph M E}
    {z : ℝ × E} {p : ℝ × M}

theorem phaseExp_first (hv : Regular E J 1 v) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hz : z ∈ region J χ) (l : ℝ) (b : ℂ) :
    HasFDerivWithinAt (coord χ fun q => phaseExp l b (v q))
      ((Complex.I * l * phaseExp l b (coord χ v z)) • Complex.ofRealCLM.comp (first J χ v z))
      (region J χ) z := by
  have hW : HasFDerivWithinAt (coord χ v) (first J χ v z) (region J χ) z :=
    ((hv χ hχ).differentiableOn (by simp) z hz).hasFDerivWithinAt
  refine ((phaseExp_deriv l b (coord χ v z)).hasFDerivAt.comp_hasFDerivWithinAt z
    hW).congr_fderiv (ContinuousLinearMap.ext fun X => ?_)
  change first J χ v z X • (Complex.I * l * phaseExp l b (coord χ v z)) =
    (Complex.I * l * phaseExp l b (coord χ v z)) * ((first J χ v z X : ℝ) : ℂ)
  rw [Complex.real_smul,mul_comm]

theorem phaseExp_smooth (l : ℝ) (b : ℂ) : ContDiff ℝ ∞ (phaseExp l b) :=
  (Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))).mul contDiff_const

theorem phaseExp_regular {m : ℕ} (hv : Regular E J m v) (l : ℝ) (b : ℂ) :
    Regular E J m fun q => phaseExp l b (v q) := fun χ hχ =>
  ((phaseExp_smooth l b).of_le (by exact_mod_cast le_top)).comp_contDiffOn (hv χ hχ)

theorem phaseExp_second (hv : Regular E J 2 v) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hz : z ∈ region J χ) (l : ℝ) (b : ℂ) (X Y : ℝ × E) :
    second J χ (fun q => phaseExp l b (v q)) z X Y =
      phaseExp l b (coord χ v z) * (Complex.I * l * (second J χ v z X Y : ℝ) -
        l ^ 2 * ((first J χ v z X * first J χ v z Y : ℝ) : ℂ)) := by
  have hv' := hv.of_le (k := 1) (by norm_num)
  have h₁ : EqOn (fun w => first J χ (fun q => phaseExp l b (v q)) w Y) (fun w =>
      (Complex.I * l * phaseExp l b (coord χ v w)) * ((first J χ v w Y : ℝ) : ℂ))
        (region J χ) := fun w hw =>
    DFunLike.congr_fun ((phaseExp_first hv' hχ hw l b).fderivWithin (region_unique w hw)) Y
  have h₂ := (phaseExp_first hv' hχ hz l b).const_mul (Complex.I * l)
  have h₃ : DifferentiableWithinAt ℝ (fun w => first J χ v w Y) (region J χ) z :=
    ((hv.two hχ).2.1 z hz).clm_apply (differentiableWithinAt_const Y)
  have h₄ := Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt z h₃.hasFDerivWithinAt
  have h₅ := (h₂.mul h₄).fderivWithin (region_unique z hz)
  have h₆ := hv.partial_partial hχ hz X Y
  rw [← (phaseExp_regular hv l b).partial_partial hχ hz X Y,fderivWithin_congr h₁ (h₁ hz)]
  refine (DFunLike.congr_fun h₅ X).trans ?_
  change (Complex.I * l * phaseExp l b (coord χ v z)) *
      ((fderivWithin ℝ (fun w => first J χ v w Y) (region J χ) z X : ℝ) : ℂ) +
    ((first J χ v z Y : ℝ) : ℂ) * (Complex.I * l * ((Complex.I * l * phaseExp l b (coord χ v z)) *
      ((first J χ v z X : ℝ) : ℂ))) = _
  rw [h₆]
  push_cast
  linear_combination (phaseExp l b (coord χ v z) * l ^ 2 * (first J χ v z X : ℂ) *
    (first J χ v z Y : ℂ)) * Complex.I_mul_I

section Preferred

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [InnerProductSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem preferred_region (hp : p.1 ∈ J.carrier) :
    coords (chartAt E p.2) p ∈ region J (chartAt E p.2) :=
  ⟨hp,(chartAt E p.2).map_source (mem_chart_source E p.2)⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- In the chart at the point the chart differential is the differential. -/
theorem first_preferred {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : ℝ × M → F)
    (hp : p.1 ∈ J.carrier) :
    first J (chartAt E p.2) w (coords (chartAt E p.2) p) = diff J w p :=
  fderivWithin_region (preferred_region hp)

variable [FiniteDimensional ℝ E] (D : NormalSlab J E M)

/-- In the chart at the point the metric components are those of the metric. -/
theorem metric_preferred : (ofNormal D).inChart (chartAt E p.2) (coords (chartAt E p.2) p) =
    D.metric p := by
  have hχ : chartAt E p.2 ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas p.2
  have hx := mem_chart_source E p.2
  have hf (X : ℝ × E) : chartFrame hχ hx X = X := NormalSlab.frame_preferred p X
  refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
  have h := (ofNormal D).inChart_frame hχ hx X Y
  rwa [hf,hf] at h

/-- The square `𝐠⁻¹(dv,dv)` of the spacetime differential. -/
def diffSquare (v : ℝ × M → ℝ) (p : ℝ × M) : ℝ :=
  diff (E := E) J v p ((D.metric p).inverse (diff J v p))

/-- `□(e^{ilv}b) = e^{ilv}b (il□v - l²𝐠⁻¹(dv,dv))`, up to the caps. -/
theorem box_phaseExp (hv : Regular E J 2 v) (hp : p.1 ∈ J.carrier) (l : ℝ) (b : ℂ) :
    box D (fun q => phaseExp l b (v q)) p = phaseExp l b (v p) *
      (Complex.I * l * (box D v p : ℝ) - l ^ 2 * (diffSquare D v p : ℝ)) := by
  let χ := chartAt E p.2
  let z := coords χ p
  let e := timeFirst (finBasisOfFinrankEq ℝ E D.dimension)
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas p.2
  have hz : z ∈ region J χ := preferred_region hp
  have hw : coord χ v z = v p :=
    NormalSlab.coord_apply (mem_chart_source E p.2) v
  have hd : first J χ v z = diff J v p := first_preferred v hp
  have hG : (ofNormal D).inChart χ z = D.metric p := metric_preferred D
  have h₁ : box D (fun q => phaseExp l b (v q)) p =
      metricTrace ((ofNormal D).inChart χ z) e
        ((ofNormal D).hessian χ (fun q => phaseExp l b (v q)) z) :=
    (ofNormal D).waveIn_eq _ hχ hz _
  have h₂ : box D v p = metricTrace ((ofNormal D).inChart χ z) e ((ofNormal D).hessian χ v z) :=
    (ofNormal D).waveIn_eq _ hχ hz _
  have h₃ := trace_square ((ofNormal D).inChart_invertible hχ hz) ((ofNormal D).inChart_symm hχ hz)
    e (first J χ v z)
  have h₄ (X Y : ℝ × E) : (ofNormal D).hessian χ (fun q => phaseExp l b (v q)) z X Y =
      phaseExp l b (v p) * (Complex.I * l * ((ofNormal D).hessian χ v z X Y : ℝ) -
        l ^ 2 * ((first J χ v z X * first J χ v z Y : ℝ) : ℂ)) := by
    have h₅ := (phaseExp_first (hv.of_le (k := 1) (by norm_num)) hχ hz l b).fderivWithin
      (region_unique z hz)
    have h₆ : first J χ (fun q => phaseExp l b (v q)) z ((ofNormal D).connection χ z X Y) =
        (Complex.I * l * phaseExp l b (coord χ v z)) *
          ((first J χ v z ((ofNormal D).connection χ z X Y) : ℝ) : ℂ) :=
      DFunLike.congr_fun h₅ _
    rw [Optical.SlabCalculus.SlabMetric.hessian_apply,
      Optical.SlabCalculus.SlabMetric.hessian_apply,phaseExp_second hv hχ hz,h₆,hw]
    push_cast
    ring
  rw [hG,hd] at h₃
  rw [h₁,h₂,diffSquare,← h₃,metricTrace,metricTrace,hG]
  simp only [h₄,hd]
  push_cast
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.real_smul]
  simp only [smul_eq_mul]
  push_cast
  ring

end Preferred
end Curvature.Aggregation.AssembledError
