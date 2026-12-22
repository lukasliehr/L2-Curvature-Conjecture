import Curvature.Optical.AngularGeometry.ProjectedRule
import Curvature.LinearAlgebra.Diagonal
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Topology

/-!
# The norm derivative on a time interval

`st:fm114-1:metric-projection`, time intervals. A smooth bundle over an interval is trivial, so the
connection is `∂_t + Γ`. Sections are only defined on the interval and the derivative at an included
endpoint is one-sided.
-/

open Module Finset Function Filter
open scoped Matrix Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Tensor

/-- The extension by zero of a function on the interval. Derivatives within the interval only use
the original values. -/
def onInterval {J : Set ℝ} {X : Type*} [Zero X] (f : J → X) : ℝ → X := extend Subtype.val f 0

theorem onInterval_apply {J : Set ℝ} {X : Type*} [Zero X] (f : J → X) (t : J) :
    onInterval f t = f t := Subtype.val_injective.extend_apply f 0 t

/-- The derivative of functions on an interval, one-sided at an included endpoint. -/
def Direction.interval {J : Set ℝ} (t : J) (hu : UniqueDiffWithinAt ℝ J t) : Direction t where
  near := 𝓝 t
  point h := h.self_of_nhds
  has f a := HasDerivWithinAt (onInterval f) a J t
  unique h k := hu.eq_deriv _ h k
  congr {f g a} h hg := by
    refine h.congr_of_eventuallyEq ?_ ?_
    · exact (eventually_nhds_subtype_iff J t fun s => onInterval g s = onInterval f s).mp
        (hg.mono fun y hy => by rw [onInterval_apply,onInterval_apply,hy])
    · rw [onInterval_apply,onInterval_apply]
      exact hg.self_of_nhds
  chain {ι _ f a φ φ'} h hφ := by
    have hd : HasDerivWithinAt (fun s i => onInterval (f i) s) a J t := hasDerivWithinAt_pi.mpr h
    have hφ' : HasFDerivAt φ φ' (fun i => onInterval (f i) t) := by
      simpa only [onInterval_apply] using hφ
    refine (hφ'.comp_hasDerivWithinAt _ hd).congr (fun s hs => ?_) ?_
    · rw [onInterval_apply _ ⟨s,hs⟩]
      exact congrArg φ (funext fun i => (onInterval_apply (f i) ⟨s,hs⟩).symm)
    · rw [onInterval_apply]
      exact congrArg φ (funext fun i => (onInterval_apply (f i) t).symm)

variable {J : Set ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A bundle with a smooth fibre metric and a compatible connection over an interval, in a
trivialization. The connection is `D_{∂_t} Y = ∂_t Y + Γ Y`. -/
structure IntervalBundle (J : Set ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  form : J → X →L[ℝ] X →L[ℝ] ℝ
  symm : ∀ t u w, form t u w = form t w u
  conn : J → X →L[ℝ] X
  compatible : ∀ t : J, ∃ h' : X →L[ℝ] X →L[ℝ] ℝ, HasDerivWithinAt (onInterval form) h' J t ∧
    ∀ u w, h' u w = form t (conn t u) w + form t u (conn t w)

namespace IntervalBundle

variable (E : IntervalBundle J X)

/-- `Y' = D_{∂_t} Y` at the time t, one-sided at an included endpoint. -/
def Has (Y : J → X) (t : J) (Y' : X) : Prop :=
  ∃ a, HasDerivWithinAt (onInterval Y) a J t ∧ a + E.conn t (Y t) = Y'

/-- The metric as a bilinear form. -/
def bilinear (t : J) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp (E.form t).toLinearMap

/-- The connection as a metric rule at one time. -/
def rule (t : J) (hu : UniqueDiffWithinAt ℝ J t) :
    AmbientRule (Direction.interval t hu) (fun _ : J => X) where
  form := E.bilinear
  symm := E.symm
  has Y Y' := E.Has Y t Y'
  unique {Y a b} h k := by
    obtain ⟨a',h,rfl⟩ := h
    obtain ⟨b',k,rfl⟩ := k
    rw [hu.eq_deriv _ h k]
  congr {Y Z a} h k := by
    obtain ⟨a',h,rfl⟩ := h
    refine ⟨a',h.congr_of_eventuallyEq ?_ ?_,by rw [k.self_of_nhds]⟩
    · exact (eventually_nhds_subtype_iff J t fun s => onInterval Z s = onInterval Y s).mp
        (k.mono fun y hy => by rw [onInterval_apply,onInterval_apply,hy])
    · rw [onInterval_apply,onInterval_apply]
      exact k.self_of_nhds
  combine {ι _ f a e e'} hf he := by
    choose d hd hE using he
    have h : HasDerivWithinAt (fun s => ∑ i, onInterval (f i) s • onInterval (e i) s)
        (∑ i, (onInterval (f i) t • d i + a i • onInterval (e i) t)) J t :=
      HasDerivWithinAt.fun_sum fun i _ => (hf i).smul (hd i)
    refine ⟨_,h.congr (fun s hs => ?_) ?_,?_⟩
    · rw [onInterval_apply _ ⟨s,hs⟩]
      exact sum_congr rfl fun i _ => by
        rw [onInterval_apply (f i) ⟨s,hs⟩,onInterval_apply (e i) ⟨s,hs⟩]
    · rw [onInterval_apply]
      exact sum_congr rfl fun i _ => by rw [onInterval_apply,onInterval_apply]
    · simp only [onInterval_apply,map_sum,map_smul,← sum_add_distrib,← hE,smul_add]
      exact sum_congr rfl fun i _ => by abel
  metric {Y Z Y' Z'} hY hZ := by
    obtain ⟨a,ha,rfl⟩ := hY
    obtain ⟨b,hb,rfl⟩ := hZ
    obtain ⟨h',hh,hc⟩ := E.compatible t
    have h := (hh.clm_apply ha).clm_apply hb
    have he : (h' (onInterval Y t) + onInterval E.form t a) (onInterval Z t) +
        onInterval E.form t (onInterval Y t) b = E.bilinear t (a + E.conn t (Y t)) (Z t) +
          E.bilinear t (Y t) (b + E.conn t (Z t)) := by
      change _ = E.form t (a + E.conn t (Y t)) (Z t) + E.form t (Y t) (b + E.conn t (Z t))
      simp only [onInterval_apply,add_apply,map_add,hc]
      ring
    rw [he] at h
    refine h.congr (fun s hs => ?_) ?_
    · rw [onInterval_apply _ ⟨s,hs⟩,onInterval_apply Y ⟨s,hs⟩,onInterval_apply Z ⟨s,hs⟩,
        onInterval_apply E.form ⟨s,hs⟩]
      rfl
    · rw [onInterval_apply,onInterval_apply,onInterval_apply,onInterval_apply]
      rfl

/-- A smooth subbundle on which the metric is positive definite. -/
structure PositiveSubbundle (E : IntervalBundle J X) where
  fibre : J → Submodule ℝ X
  positive : ∀ t, ∀ u ∈ fibre t, u ≠ 0 → 0 < E.form t u u
  frame : ∀ t : J, ∃ (k : ℕ) (s : Fin k → J → X),
    (∀ i, DifferentiableWithinAt ℝ (onInterval (s i)) J t) ∧
      ∀ᶠ y in 𝓝 t, LinearIndependent ℝ (fun i => s i y) ∧
        Submodule.span ℝ (Set.range fun i => s i y) = fibre y

namespace PositiveSubbundle

variable {E} (S : E.PositiveSubbundle)

instance (t : J) : FiniteDimensional ℝ (S.fibre t) := by
  obtain ⟨k,s,-,hb⟩ := S.frame t
  rw [← hb.self_of_nhds.2]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem nondegenerate (t : J) : AngularGeometry.Nondegenerate (E.bilinear t) (S.fibre t) := by
  intro u hu h
  by_contra hn
  exact (S.positive t u hu hn).ne' (h u hu)

/-- The induced metric on the fibres. -/
def flat (t : J) : S.fibre t ≃ₗ[ℝ] Dual ℝ (S.fibre t) := inducedFlat (S.nondegenerate t)

/-- The projected connection `D^S_{∂_t} = π_S D_{∂_t}`. -/
def rule (t : J) (hu : UniqueDiffWithinAt ℝ J t) :
    MetricRule (Direction.interval t hu) (fun y => S.fibre y) :=
  (E.rule t hu).project S.fibre S.nondegenerate (by
    obtain ⟨k,s,hs,hb⟩ := S.frame t
    exact ⟨k,s,fun i => _,fun i => ⟨_,(hs i).hasDerivWithinAt,rfl⟩,hb⟩)

variable {r s : ℕ}

/-- The norm of a tensor over `S`. -/
def norm (t : J) (F : Tensor (S.fibre t) r s) : ℝ := metricNorm (S.flat t) F

theorem norm_sq (t : J) (F : Tensor (S.fibre t) r s) :
    S.norm t F ^ 2 = metricPair (S.flat t) r s F F := by
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := (E.bilinear t).domRestrict₁₂ (S.fibre t) (S.fibre t))
    (fun u w => E.symm t u w) (fun u hu => S.positive t u u.2 fun h => hu (Subtype.ext h)) rfl
  refine Real.sq_sqrt ?_
  rw [metricPair_ortho (b := b) fun i j => hb i j]
  exact sum_nonneg fun q _ => mul_self_nonneg _

/-- `∂_t |F|² = 2 ⟨D^S_{∂_t} F,F⟩` on an interval of positive length, one-sided at the included
endpoints. -/
theorem norm_derivative (hJ : J.OrdConnected) (hn : J.Nontrivial) (t : J) :
    ∃ hu : UniqueDiffWithinAt ℝ J t, ∀ {F : ∀ y, Tensor (S.fibre y) r s}
      {F' : Tensor (S.fibre t) r s}, (S.rule t hu).HasTensor F F' →
        HasDerivWithinAt (onInterval fun y => S.norm y (F y) ^ 2)
          (2 * metricPair (S.flat t) r s F' (F t)) J t := by
  have hc : Convex ℝ J := hJ.convex
  have hu := uniqueDiffOn_convex hc (hc.nontrivial_iff_nonempty_interior.mp hn) t t.2
  refine ⟨hu,fun {F F'} h => ?_⟩
  simp only [S.norm_sq]
  exact h.square

end PositiveSubbundle
end IntervalBundle

end Curvature.Optical.AngularGeometry
