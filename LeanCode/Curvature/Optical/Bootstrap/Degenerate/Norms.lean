import Curvature.Optical.Bootstrap.Degenerate.Cap
import Curvature.Optical.Hodge.Analysis.Besov

/-!
# Vanishing of all-time geometric norms

For `st:fd112-2:zero` prove the literal heat-block identities with
the specified zero classes. The weak spatial equation uses the
weighted Hodge adjoint and the time equation is on the open slab.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Degenerate

open Sharp (X Cutoff time slab openSlab)
open Sharp.Frame (Leaf SlabField ListSpace)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type*} [NormedAddCommGroup E]

omit [NormedAddCommGroup E] in
theorem on_time {V : Type*} {f g : PlaneEvent → V} (he : EqOn f g (Planar.strip s))
    (x : X) : (fun t => f (t,x)) =ᵐ[time s] fun t => g (t,x) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using he ⟨ht,mem_univ _⟩

theorem ray {f : PlaneEvent → E} (hf : EqOn f 0 (Planar.strip s)) :
    Sharp.Q s f = 0 := by
  have he (x : X) : eLpNorm (fun t => f (t,x)) 2 (time s) = 0 := by
    rw [eLpNorm_congr_ae (on_time hf x)]
    simp
  simp [Sharp.Q,Sharp.xt,he]
  exact EventuallyEq.rfl

variable {r : ℕ} (A : Selection C p K₀ h η s)

theorem entries {F : SlabField 0 r} (hf : EqOn F 0 (Planar.strip s)) :
    EqOn (A.setting.list F) 0 (Planar.strip s) := by
  intro z hz
  simp only [Hodge.Setting.list,hf hz,Pi.zero_apply,map_zero]

theorem scalar_entries {f : PlaneEvent → ℝ} (hf : EqOn f 0 (Planar.strip s)) :
    EqOn (A.setting.list (scalarField f)) 0 (Planar.strip s) := by
  apply entries
  intro z hz
  simp only [scalarField,hf hz,Pi.zero_apply,map_zero]

open Hodge.Comparison in
theorem blocks_zero (L : Hodge.Comparison A.setting) :
    L.B0 p (0 : Time s × X → ListSpace r) = 0 := by
  have hv (t : Time s) (j : ℕ) :
      L.output p (0 : Time s × X → ListSpace r) j t = 0 := by
    have hs : Fourier.ProductL2.slice (L.leaf t).P.μ (0 : Time s × X → ListSpace r) t = 0 :=
      Fourier.ProductL2.slice_of_ae (Lp.coeFn_zero _ _ _).symm
    rw [output,sample,hs]
    simp only [Hodge.Comparison.read,block,map_zero]
    rfl
  have ha : L.AllTimes p (0 : Time s × X → ListSpace r) := by
    refine ⟨aestronglyMeasurable_zero,fun t => ?_,fun j => ?_⟩
    · exact MemLp.zero
    simp only [show L.output p (0 : Time s × X → ListSpace r) j = 0 from funext (fun t => hv t j)]
    exact stronglyMeasurable_zero
  have hn (t : Time s) : L.areaNorm t (0 : PairList r) = 0 := by
    simp [areaNorm]
  rw [B0,if_pos ha]
  simp [hv,hn]

theorem blocks (L : Hodge.Comparison A.setting) {u : PlaneEvent → ListSpace r}
    (hu : EqOn u 0 (Planar.strip s)) :
    L.B0 p (fun z : Time s × X => u (z.1,z.2)) = 0 := by
  have he : (fun z : Time s × X => u (z.1,z.2)) = 0 :=
    funext fun z => hu ⟨z.1.property,mem_univ _⟩
  rw [he,blocks_zero]

theorem spatial {F : SlabField 0 r} (hf : EqOn F 0 (Planar.strip s)) :
    A.setting.WeakGradient (A.setting.list (fun z => A.setting.n z • F z)) 0 := by
  have hg : A.setting.WeakGradient (0 : PlaneEvent → ListSpace (0+r)) 0 := by
    intro Z
    simp
  have hz : EqOn (A.setting.list (fun z => A.setting.n z • F z)) 0 (Planar.strip s) := by
    apply entries
    exact fun z h => by rw [hf h,Pi.zero_apply,smul_zero]
  refine hg.congr ?_ EventuallyEq.rfl
  rw [Sharp.slab_closed]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z h
  exact (hz h).symm

end Curvature.Optical.Bootstrap.Degenerate
