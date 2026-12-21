import Curvature.Registration.GaugeUniqueness.Harmonic

/-!
# The two harmonic coordinate maps have a common second jet

Their first differential is the identity on the whole open middle
slice of each solve. Differentiating on that slice handles every
spatial slot, including over the spatial rim of the compact cap.
The time-time entry follows from the scalar wave equation.

See `st:registration:gauge-uniqueness`.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge

open Einstein
open Sobolev (axis Domain)


variable {U O V : Set X} {g h : Field} {A : Prop} {b r : ℝ} {x : X} {Z Y : X → X}

theorem axis_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L M : X →L[ℝ] E} (he : ∀ i, L (axis i) = M (axis i)) : L = M := by
  apply ContinuousLinearMap.coe_injective
  apply (RicciCoordinates.basis 4).ext
  intro i
  rw [RicciCoordinates.basis_apply]
  exact he i

theorem second_component (ho : IsOpen U) (hz : ContDiffOn ℝ ∞ Z U)
    (hx : x ∈ U) (i j k : Fin 4) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => Z z k) y (axis j)) x (axis i) =
      (fderiv ℝ (fderiv ℝ Z) x (axis i) (axis j)) k := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj k
  have he : (fun y => fderiv ℝ (fun z => Z z k) y (axis j)) =ᶠ[𝓝 x]
      L ∘ (fun y => fderiv ℝ Z y (axis j)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact project_deriv ((hz.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)) _ _
  have hd := (((hz.fderiv_of_isOpen ho (m := ∞) (by simp)).contDiffAt
    (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  rw [he.fderiv_eq,(L.hasFDerivAt.comp x (Chart.hasFDerivAt_eval hd (axis j))).fderiv]
  rfl

theorem middle_derivative (b : ℝ) (y : Domain 3) :
    HasFDerivAt (point b)
      (spacetime.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (Domain 3))) y :=
  spacetime.toContinuousLinearMap.hasFDerivAt.comp y (hasFDerivAt_prodMk_right b y)

namespace Coordinates

variable (p : Coordinates O b r g A U Z)
include p

theorem on_cap (hx : x ∈ cap b r) : Z x = point 0 (spacePart x) := by
  have he : point b (spacePart x) = x := by rw [← hx.1,point_spacePart]
  have hi := p.initial (spacePart x) (he.symm ▸ p.contains hx)
  rw [he] at hi
  exact hi.1

theorem deriv_middle {y : Domain 3} (hy : point b y ∈ U) :
    fderiv ℝ Z (point b y) = ContinuousLinearMap.id ℝ X := by
  have hz := ((p.smooth.contDiffAt (p.openSet.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have he : Z ∘ point b =ᶠ[𝓝 y] point 0 := by
    filter_upwards [(middle_derivative b y).continuousAt.preimage_mem_nhds
      (p.openSet.mem_nhds hy)] with z hz
    exact (p.initial z hz).1
  have he' := (hz.comp y (middle_derivative b y)).unique
    ((middle_derivative 0 y).congr_of_eventuallyEq he)
  apply axis_ext
  intro i
  cases i using Fin.cases with
  | zero => exact (p.initial _ hy).2
  | succ i =>
    have hh := DFunLike.congr_fun he' (axis i)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hh
    change fderiv ℝ Z (point b y) (spacetime (0,axis i)) = spacetime (0,axis i) at hh
    rw [spacetime_space] at hh
    exact hh

theorem deriv_cap (hx : x ∈ cap b r) :
    fderiv ℝ Z x = ContinuousLinearMap.id ℝ X := by
  rw [cap_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact p.deriv_middle (p.contains (cap_point.mpr hy))

theorem second_spatial (hx : x ∈ cap b r) (j : Fin 3) :
    fderiv ℝ (fderiv ℝ Z) x (axis j.succ) = 0 := by
  rw [cap_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hu := p.contains (cap_point.mpr hy)
  have he : fderiv ℝ Z ∘ point b =ᶠ[𝓝 y] fun _ => ContinuousLinearMap.id ℝ X :=
    ((middle_derivative b y).continuousAt.eventually (p.openSet.eventually_mem hu)).mono
      fun _ hh => p.deriv_middle hh
  have hd := (((p.smooth.fderiv_of_isOpen p.openSet (m := ∞) (by simp)).contDiffAt
    (p.openSet.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hh := (hd.comp y (middle_derivative b y)).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.id ℝ X) y).congr_of_eventuallyEq he)
  rw [← spacetime_space]
  exact DFunLike.congr_fun hh (axis j)

theorem second_symm (hx : x ∈ cap b r) (u v : X) :
    fderiv ℝ (fderiv ℝ Z) x u v = fderiv ℝ (fderiv ℝ Z) x v u :=
  (p.smooth.contDiffAt (p.openSet.mem_nhds (p.contains hx))).isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) u v

theorem time_time (hx : x ∈ cap b r) (μ : Fin 4) :
    (g x).val⁻¹ 0 0 * (fderiv ℝ (fderiv ℝ Z) x (axis 0) (axis 0)) μ =
      ∑ i, ∑ j, (g x).val⁻¹ i j * christoffel (g x) (jet g x) μ i j := by
  have hm := p.contains hx
  have hd := (p.smooth.contDiffAt (p.openSet.mem_nhds hm)).differentiableAt (by simp)
  have hw := p.waves x hm μ
  have h₀ (k : Fin 4) :
      fderiv ℝ (fun z => Z z μ) x (axis k) = if k = μ then 1 else 0 := by
    rw [project_deriv hd,p.deriv_cap hx]
    simp [axis,eq_comm]
  simp only [scalarWave,second_component p.openSet p.smooth hm,h₀,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    mul_sub,Finset.sum_sub_distrib] at hw
  refine Eq.trans ?_ (sub_eq_zero.mp hw)
  have ht (j : Fin 3) : fderiv ℝ (fderiv ℝ Z) x (axis 0) (axis j.succ) = 0 := by
    rw [p.second_symm hx,p.second_spatial hx]
    rfl
  simp only [Fin.sum_univ_succ,p.second_spatial hx,ht,zero_apply,PiLp.zero_apply,
    mul_zero,Finset.sum_const_zero,add_zero]

theorem same_second (q : Coordinates O b r h A V Y) (hx : x ∈ cap b r)
    (h₀ : g x = h x) (h₁ : jet g x = jet h x) (ht : (g x).val⁻¹ 0 0 < 0) :
    fderiv ℝ (fderiv ℝ Z) x = fderiv ℝ (fderiv ℝ Y) x := by
  apply axis_ext
  intro i
  cases i using Fin.cases with
  | succ i => rw [p.second_spatial hx,q.second_spatial hx]
  | zero =>
    apply axis_ext
    intro j
    cases j using Fin.cases with
    | succ j =>
      rw [p.second_symm hx,q.second_symm hx,p.second_spatial hx,q.second_spatial hx]
    | zero =>
      ext μ
      apply mul_left_cancel₀ ht.ne
      rw [p.time_time hx,h₀,h₁,q.time_time hx]

end Coordinates
end Curvature.Registration.Gauge
