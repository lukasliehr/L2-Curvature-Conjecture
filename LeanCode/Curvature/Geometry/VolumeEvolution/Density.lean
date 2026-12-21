import Curvature.Geometry.NormalFoliation.Coordinates
import Curvature.Geometry.Gram
import Curvature.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Evolution of a spatial density in a block chart

For `st:geometry:volume-evolution-lemma`, apply Jacobi's determinant identity
to the Gram matrix at fixed spatial coordinates. The trace is taken with
the actual inverse of the slice metric.
-/

open Filter Module Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology Real
noncomputable section

namespace Curvature.NormalFoliation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set (ℝ × E)} {n : ℝ × E → ℝ}
    {h : ℝ × E → Form E} {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E}

/-- Positive density in spatial coordinates specified by a fixed basis. -/
def density (b : Basis ι ℝ E) (h : ℝ × E → Form E) (z : ℝ × E) :=
  √(gram (h z) b).det

/-- Jacobi's identity for the metric derivative in any fixed basis. -/
theorem density_derivative {A : ℝ → Matrix ι ι ℝ} {K : Matrix ι ι ℝ} {t a : ℝ}
    (hp : 0 < (A t).det) (hA : ∀ i j, HasDerivAt (fun s => A s i j) (-2*a*K i j) t) :
    HasDerivAt (fun s => √(A s).det)
      (-a * ((A t)⁻¹ * K).trace * √(A t).det) t := by
  let L : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
    LinearMap.toContinuousLinearMap {
      toFun := Matrix.of
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hd : HasDerivAt A ((-2*a) • K) t := by
    have hc : HasDerivAt (fun s : ℝ => fun i j => A s i j)
        (fun i j => -2*a*K i j) t :=
      hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hA i)
    exact L.hasFDerivAt.comp_hasDerivAt t hc
  have hh := (hasDerivAt_det hd hp.ne').sqrt hp.ne'
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at hh
  have he : (A t).det * (-2*a*((A t)⁻¹ * K).trace) / (2 * √(A t).det) =
      -a * ((A t)⁻¹ * K).trace * √(A t).det := by
    apply (div_eq_iff (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hp).ne')).mpr
    linear_combination 2 * a * ((A t)⁻¹ * K).trace * (Real.sq_sqrt hp.le)
  exact he ▸ hh

omit [FiniteDimensional ℝ E] in
theorem time_derivative {f : ℝ × E → ℝ} (hd : DifferentiableAt ℝ f z) :
    HasDerivAt (fun s => f (s,z.2)) (fderiv ℝ f z (time E)) z.1 := by
  obtain ⟨t,x⟩ := z
  exact hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

namespace Block
variable (B : Block U n h g)
include B

omit [FiniteDimensional ℝ E] in
theorem det_pos (hz : z ∈ U) (b : Basis ι ℝ E) : 0 < (gram (h z) b).det :=
  gram_det_positive b (h z).toBilinForm (B.spatial_symm hz) (B.spacelike z hz)

omit [FiniteDimensional ℝ E] in
theorem density_pos (hz : z ∈ U) (b : Basis ι ℝ E) : 0 < density b h z :=
  Real.sqrt_pos.mpr (B.det_pos hz b)

omit [FiniteDimensional ℝ E] in
theorem density_smooth (b : Basis ι ℝ E) : ContDiffOn ℝ ∞ (density b h) U := by
  have hd : ContDiffOn ℝ ∞ (fun z => (gram (h z) b).det) U := by
    simp only [Matrix.det_apply',gram_apply]
    apply ContDiffOn.sum
    intro σ _
    apply contDiffOn_const.mul
    apply contDiffOn_prod
    intro i _
    exact (B.spatial.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact hd.sqrt fun _ hz => (B.det_pos hz b).ne'

theorem volume_evolution (hz : z ∈ U) (b : Basis ι ℝ E) :
    HasDerivAt (fun s => density b h (s,z.2))
      (-n z * mean h (k n g) z * density b h z) z.1 := by
  have he : ((gram (h z) b)⁻¹ * gram (k n g z) b).trace = mean h (k n g) z := by
    rw [B.mean_coordinates hz b, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [gram_apply,B.k_symm hz]
  rw [← he]
  apply density_derivative (A := fun s => gram (h (s,z.2)) b) (K := gram (k n g z) b)
    (B.det_pos hz b)
  intro i j
  rw [gram_apply,← B.metric_evolution_entries hz b i j]
  have hd := ((B.dh hz).clm_apply (differentiableAt_const (b i))).clm_apply
    (differentiableAt_const (b j))
  simp only [gram_apply]
  exact time_derivative hd

theorem density_fderiv (hz : z ∈ U) (b : Basis ι ℝ E) :
    fderiv ℝ (density b h) z (time E) = -n z * mean h (k n g) z * density b h z := by
  have hd := ((B.density_smooth b).contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have he : HasDerivAt (fun s => density b h (s,z.2)) (fderiv ℝ (density b h) z (time E)) z.1 :=
    time_derivative hd
  exact he.unique (B.volume_evolution hz b)

theorem density_eq (b : Basis ι ℝ E) {I : Set ℝ} (ho : IsOpen I) (hi : I.OrdConnected)
    (x : E) (hx : ∀ s ∈ I, (s,x) ∈ U) (hH : ∀ s ∈ I, mean h (k n g) (s,x) = 0)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    density b h (s,x) = density b h (t,x) := by
  have hd (u) (hu : u ∈ I) : HasDerivAt (fun v => density b h (v,x)) 0 u := by
    simpa only [hH u hu,mul_zero,zero_mul] using B.volume_evolution (hx u hu) b
  exact ho.is_const_of_deriv_eq_zero hi.convex.isPreconnected
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun _ hu => (hd _ hu).deriv) hs ht

end Block
end Curvature.NormalFoliation
