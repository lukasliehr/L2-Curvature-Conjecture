import Curvature.Optical.Bootstrap.Joint.Cap.Initial
import Curvature.Optical.Bootstrap.Joint.Path.Basic
import Curvature.Optical.Bootstrap.Integrated.Increment
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Constant initial paths and the two terms in the joint increment

For step 4 of `st:fd112-2:mass` the initial slices determine
constant paths. On a common full set of rays the initial value and
the two primitives recover the original field at every time.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab time primitive)
open Heat (Profiles)
open Heat.Parameter (Time)
open Planar.Bands (fixedRealFourier)
open Planar.Euclidean (Output)
open Fourier.ProductL2 (slice)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {V : Type*}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def capPath (u : PlaneEvent → V) (z : PlaneEvent) := u (0,z.2)

variable [NormedAddCommGroup V] {u f g : PlaneEvent → V}

theorem cap_path (s : ℝ) (hu : MemLp (fun x => u (0,x)) 2 volume) :
    Path s (capPath u) :=
  ⟨hu.comp_snd (time s),fun _ => hu.toLp _,continuous_const,fun _ => hu.coeFn_toLp⟩

theorem cap_besov [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (u : PlaneEvent → V) :
    A.besov (capPath u) ≤ fixedRealFourier C (slice volume u 0) := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun _ => le_rfl)

theorem cap_paths :
    Path s (capPath (A.setting.list A.w)) ∧ Path s (capPath A.mass) ∧
    A.besov (capPath (A.setting.list A.w)) + A.besov (capPath A.mass) ≤
      ENNReal.ofReal (capCost K₀ p * η) := by
  obtain ⟨hw,hm,hb⟩ := initial A
  exact ⟨cap_path s hw,cap_path s hm,
    (add_le_add (cap_besov A _) (cap_besov A _)).trans hb⟩

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem fixed_rays (hs : 0 < s) (hu : ContDiffOn ℝ ∞ u (Planar.strip s))
    (hw : Hodge.WeakTime s u (f+g)) (hf : Output s f) (hg : Output s g) :
    ∀ᵐ x ∂volume, ∀ t : Time s,
      u (t,x) = u (0,x) + primitive s f (t,x) + primitive s g (t,x) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let F : Fin 2 → PlaneEvent → V := ![f,g]
  have hr (i : Fin 2) : ∀ᵐ x ∂volume, Integrable (fun t => F i (t,x)) (time s) := by
    fin_cases i
    · exact hf.rays
    exact hg.rays
  have he : Hodge.WeakTime s u (∑ i, F i) := by
    rw [Fin.sum_univ_two]
    exact hw
  filter_upwards [Integrated.increment hs hu hr he] with x hx t
  have hi := hx t t.property
  rw [Fin.sum_univ_two] at hi
  rw [add_assoc,add_comm]
  exact (sub_eq_iff_eq_add.mp hi.symm)

theorem fixed_slab (hs : 0 < s) (hu : ContDiffOn ℝ ∞ u (Planar.strip s))
    (hw : Hodge.WeakTime s u (f+g)) (hf : Output s f) (hg : Output s g) :
    u =ᵐ[slab s] capPath u + primitive s f + primitive s g := by
  filter_upwards [RaySup.mem_strip s,Measure.quasiMeasurePreserving_snd.ae
    (fixed_rays hs hu hw hf hg)] with z hz hx
  exact hx ⟨z.1,hz.1⟩

end Curvature.Optical.Bootstrap.Joint
