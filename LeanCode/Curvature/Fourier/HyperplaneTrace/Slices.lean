import Curvature.Fourier.HyperplaneTrace.Model
import Curvature.Measure.ProductVolume
import Curvature.Fourier.TimeSlices.Integrate

/-!
# Compact sections of the Euclidean product

In `sc:fourier:hyperplane-trace`, split the time coordinate first.
Every horizontal section is a compact smooth test. The L²-valued
primitive identity follows by integrating the classical vertical
derivative and then identifying the resulting L² representative.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real ContDiff Distributions Topology
noncomputable section

namespace Curvature.Fourier.HyperplaneTrace
open Sobolev (L2Class Domain Hs Gradient axis classicalGradient)
open TimeSlices (length interval_eq primitive_continuous)
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def time (d : ℕ) := Fin.castAdd d (0 : Fin 1)

theorem prepend_space (t : ℝ) (y : Domain d) (i : Fin d) :
    prependTime d (t,y) (Fin.natAdd 1 i) = y i :=
  concat_natAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr t) y i

theorem prepend_axis (d : ℕ) : prependTime d (1,0) = axis (time d) := by
  ext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [Subsingleton.elim k (0 : Fin 1),prependTime_first]
    simp [axis,time]
  · have hn : Fin.natAdd 1 k ≠ time d := by
      intro he
      have hh : 1 + k.val = 0 := congrArg Fin.val he
      omega
    rw [prepend_space]
    simp [axis,hn]

theorem prepend_spatial (i : Fin d) : prependTime d (0,axis i) = axis (Fin.natAdd 1 i) := by
  ext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · have hn : Fin.castAdd d (0 : Fin 1) ≠ Fin.natAdd 1 i := by
      intro he
      have hh : 0 = 1 + i.val := congrArg Fin.val he
      omega
    rw [Subsingleton.elim k (0 : Fin 1),prependTime_first]
    simp [axis,hn]
  · rw [prepend_space]
    simp [axis]

def function (φ : Test (1+d) E) : ℝ × Domain d → E := φ ∘ prependTime d

theorem smooth (φ : Test (1+d) E) : ContDiff ℝ ∞ (function φ) :=
  φ.contDiff.comp (prependTime d).contDiff

theorem compact (φ : Test (1+d) E) : HasCompactSupport (function φ) :=
  φ.hasCompactSupport.comp_homeomorph (prependTime d).toHomeomorph

def vertical (φ : Test (1+d) E) : Test (1+d) E :=
  ⟨fun x => fderiv ℝ φ x (axis (time d)),
    (φ.contDiff.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiff_const,
    φ.hasCompactSupport.fderiv_apply ℝ _,subset_univ _⟩

theorem vertical_deriv (φ : Test (1+d) E) (t : ℝ) (y : Domain d) :
    HasDerivAt (fun s => function φ (s,y)) (function (vertical φ) (t,y)) t := by
  have hh := (prependTime d).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
  have hd := (φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hh
  change HasDerivAt _ (fderiv ℝ φ _ (prependTime d (1,0))) t at hd
  rw [prepend_axis] at hd
  exact hd

def sectionAt (φ : Test (1+d) E) (t : ℝ) : Test d E :=
  ⟨fun y => function φ (t,y),(smooth φ).comp (contDiff_const.prodMk contDiff_id),
    HasCompactSupport.intro ((compact φ).image continuous_snd) (fun y hy =>
      image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(t,y),h,rfl⟩)),subset_univ _⟩

theorem section_deriv (φ : Test (1+d) E) (t : ℝ) (y : Domain d) (i : Fin d) :
    classicalGradient (sectionAt φ t) y i =
      classicalGradient φ (prependTime d (t,y)) (Fin.natAdd 1 i) := by
  have hh := (prependTime d).toContinuousLinearMap.hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
  have he := DFunLike.congr_fun
    ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp y hh).fderiv (axis i)
  change _ = fderiv ℝ φ _ (prependTime d (0,axis i)) at he
  rw [prepend_spatial] at he
  exact he

def mass {n : ℕ} (φ : Test n E) (x : Domain n) :=
  ‖φ x‖^2 + ‖classicalGradient φ x‖^2

theorem mass_split (φ : Test (1+d) E) (t : ℝ) (y : Domain d) :
    mass φ (prependTime d (t,y)) =
      mass (sectionAt φ t) y + ‖function (vertical φ) (t,y)‖^2 := by
  rw [mass,Sobolev.gradient_norm_sq,Fin.sum_univ_add,Fin.sum_univ_one,mass,
    Sobolev.gradient_norm_sq]
  simp_rw [section_deriv]
  rw [add_assoc,add_comm (∑ _ : Fin d, _)]
  rfl

theorem mass_integrable {n : ℕ} (φ : Test n E) : Integrable (mass φ) := by
  have hf : MemLp φ 2 volume := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hg := Sobolev.classicalGradient_memLp (φ.contDiff.of_le (by simp)) φ.hasCompactSupport 2
  exact ((memLp_two_iff_integrable_sq_norm hf.1).mp hf).fun_add
    ((memLp_two_iff_integrable_sq_norm hg.1).mp hg)

def path (φ : Test (1+d) E) (t : ℝ) := ProductL2.slice volume (function φ) t

theorem path_ae (φ : Test (1+d) E) (t : ℝ) :
    ⇑(path φ t) =ᵐ[volume] fun y => function φ (t,y) :=
  ProductL2.coe_slice ((sectionAt φ t).continuous.memLp_of_hasCompactSupport
    (sectionAt φ t).hasCompactSupport)

theorem path_zero (φ : Test (1+d) E) {t : ℝ} (ht : t ∉ Prod.fst '' tsupport (function φ)) :
    path φ t = 0 := by
  apply Lp.ext
  refine (path_ae φ t).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero E 2 volume).symm)
  exact .of_forall fun y => image_eq_zero_of_notMem_tsupport (fun h => ht ⟨(t,y),h,rfl⟩)

variable [FiniteDimensional ℝ E]
local instance complete : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem path_mem (φ : Test (1+d) E) : MemLp (path φ) 2 volume := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure (Domain d))) :=
    (Fourier.separable_euclidean_L2 d ℝ).1
  exact (ProductL2.mem_slice (smooth φ).continuous.stronglyMeasurable
    ((smooth φ).continuous.memLp_of_hasCompactSupport (compact φ))).1

theorem path_formula (φ : Test (1+d) E) {a t : ℝ} (hat : a ≤ t) :
    path φ t = path φ a + ∫ r in a..t, path (vertical φ) r := by
  have hi : Integrable (path (vertical φ)) (length a t) :=
    ((path_mem (vertical φ)).mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hv := (TimeSlices.integrate_joint hi (smooth (vertical φ)).continuous.stronglyMeasurable
    (Eventually.of_forall fun r => (path_ae (vertical φ) r).symm)).2.2
  rw [interval_eq hat]
  apply Lp.ext
  filter_upwards [path_ae φ t,path_ae φ a,hv,
    Lp.coeFn_add (path φ a) (∫ r, path (vertical φ) r ∂length a t)] with y ht ha hy he
  rw [he,Pi.add_apply,ht,ha,← hy,← interval_eq hat]
  have hc : Continuous (fun r => function (vertical φ) (r,y)) :=
    (smooth (vertical φ)).continuous.comp (continuous_id.prodMk continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => vertical_deriv φ r y) (hc.intervalIntegrable _ _),add_sub_cancel]

theorem path_continuous (φ : Test (1+d) E) {a b : ℝ} (hab : a ≤ b) :
    ContinuousOn (path φ) (Icc a b) := by
  have hi : Integrable (path (vertical φ)) (length a b) :=
    ((path_mem (vertical φ)).mono_measure Measure.restrict_le_self).integrable (by norm_num)
  exact (continuousOn_const.add (primitive_continuous hab hi)).congr fun t ht =>
    path_formula φ ht.1

end Curvature.Fourier.HyperplaneTrace
