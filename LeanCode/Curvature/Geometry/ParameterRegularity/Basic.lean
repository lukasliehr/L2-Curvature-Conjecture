import Curvature.Analysis.TimeDerivative
import Curvature.Analysis.MixedProduct
import Curvature.Geometry.AlongMap.Directional

/-!
# Spatial words and one time derivative

Definition 10.44 (`st:fd010-1:parameter-regularity`). Spatial
derivatives are line derivatives along individual axes. Their existence
is a hypothesis, with no joint differentiability imposed. Time uses
the within-interval derivative, including either included endpoint.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parameter
open Sobolev (Domain axis)

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A spatial coordinate derivative at fixed time. -/
def space (i : Fin d) (f : ℝ × Domain d → E) (z : ℝ × Domain d) : E :=
  lineDeriv ℝ (fun x => f (z.1,x)) z.2 (axis i)

/-- The newest spatial derivative occupies the first position. -/
def spatial : List (Fin d) → (ℝ × Domain d → E) → ℝ × Domain d → E
  | [], f => f
  | i :: l, f => space i (spatial l f)

@[simp] theorem spatial_nil (f : ℝ × Domain d → E) : spatial [] f = f := rfl
@[simp] theorem spatial_cons (i : Fin d) (l : List (Fin d)) (f : ℝ × Domain d → E) :
    spatial (i :: l) f = space i (spatial l f) := rfl

theorem spatial_append (l k : List (Fin d)) (f : ℝ × Domain d → E) :
    spatial (l ++ k) f = spatial l (spatial k f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,spatial_cons,ih]

def time (I : Set ℝ) (f : ℝ × Domain d → E) (z : ℝ × Domain d) : E :=
  derivWithin (fun t => f (t,z.2)) I z.1

/-- Conditions for a single spatial word. -/
structure Level (I : Set ℝ) (U : Set (Domain d)) (f : ℝ × Domain d → E) : Prop where
  continuous : ContinuousOn f (I ×ˢ U)
  hasSpace : ∀ i t, t ∈ I → ∀ x ∈ U,
    HasLineDerivAt ℝ (fun y => f (t,y)) (space i f (t,x)) x (axis i)
  hasTime : ∀ t ∈ I, ∀ x ∈ U, HasDerivWithinAt (fun s => f (s,x)) (time I f (t,x)) I t
  continuousTime : ContinuousOn (time I f) (I ×ˢ U)

/-- The spatial domain may be empty and the time interval may be
unbounded or half-open. The empty word refers to f itself. -/
structure Regular (I : Set ℝ) (U : Set (Domain d)) (f : ℝ × Domain d → E) : Prop where
  interval : I.OrdConnected
  nonempty : (interior I).Nonempty
  openSpace : IsOpen U
  level : ∀ l, Level I U (spatial l f)

/-- For a chart component, impose the condition on every product box
contained in the domain of that component. -/
def OnBoxes (D : Set (ℝ × Domain d)) (f : ℝ × Domain d → E) : Prop :=
  ∀ (I : Set ℝ) (U : Set (Domain d)), I.OrdConnected → (interior I).Nonempty → IsOpen U →
    I ×ˢ U ⊆ D → Regular I U f

variable {I J : Set ℝ} {U V : Set (Domain d)} {f g : ℝ × Domain d → E}

theorem space_congr (ho : IsOpen U) (he : EqOn f g (I ×ˢ U)) (i : Fin d) :
    EqOn (space i f) (space i g) (I ×ˢ U) := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have hh : (fun y => f (t,y)) =ᶠ[𝓝 x] fun y => g (t,y) :=
    (ho.eventually_mem hx).mono fun _ hy => he ⟨ht,hy⟩
  exact hh.lineDeriv_eq

theorem spatial_congr (ho : IsOpen U) (he : EqOn f g (I ×ˢ U)) (l : List (Fin d)) :
    EqOn (spatial l f) (spatial l g) (I ×ˢ U) := by
  induction l with
  | nil => exact he
  | cons i l ih => exact space_congr ho ih i

theorem Level.replace (h : Level I U f) (ho : IsOpen U)
    (hu : UniqueDiffOn ℝ I) (he : EqOn g f (I ×ˢ U)) : Level I U g := by
  have ht (t) (ht : t ∈ I) (x) (hx : x ∈ U) :
      HasDerivWithinAt (fun s => g (s,x)) (time I f (t,x)) I t :=
    (h.hasTime t ht x hx).congr (fun _ hs => he ⟨hs,hx⟩) (he ⟨ht,hx⟩)
  have he' : EqOn (time I g) (time I f) (I ×ˢ U) :=
    fun z hz => (ht z.1 hz.1 z.2 hz.2).derivWithin (hu _ hz.1)
  refine ⟨h.continuous.congr (fun _ hz => he hz),?_,?_,
    h.continuousTime.congr (fun _ hz => he' hz)⟩
  · intro i t ht x hx
    rw [space_congr ho he i (show (t,x) ∈ I ×ˢ U from ⟨ht,hx⟩)]
    exact (h.hasSpace i t ht x hx).congr_of_eventuallyEq
      ((ho.eventually_mem hx).mono fun y hy => he ⟨ht,hy⟩)
  · intro t h₁ x hx
    rw [he' (show (t,x) ∈ I ×ˢ U from ⟨h₁,hx⟩)]
    exact ht t h₁ x hx

theorem Regular.uniqueDiff (h : Regular I U f) : UniqueDiffOn ℝ I :=
  Time.uniqueDiff h.interval (h.interval.convex.nontrivial_iff_nonempty_interior.mpr h.nonempty)

theorem Regular.base (h : Regular I U f) : Level I U f := h.level []

theorem Regular.word (h : Regular I U f) (l : List (Fin d)) : Regular I U (spatial l f) :=
  ⟨h.interval,h.nonempty,h.openSpace,fun k => by rw [← spatial_append]; exact h.level _⟩

theorem Regular.space (h : Regular I U f) (i : Fin d) : Regular I U (space i f) := h.word [i]

theorem Regular.congr (h : Regular I U f) (he : EqOn g f (I ×ˢ U)) : Regular I U g :=
  ⟨h.interval,h.nonempty,h.openSpace,fun l =>
    (h.level l).replace h.openSpace h.uniqueDiff (spatial_congr h.openSpace he l)⟩

theorem Regular.restrict (h : Regular I U f) (hJ : J.OrdConnected) (hne : (interior J).Nonempty)
    (ho : IsOpen V) (hj : J ⊆ I) (hv : V ⊆ U) : Regular J V f := by
  refine ⟨hJ,hne,ho,fun l => ?_⟩
  have hl := h.level l
  have hu := uniqueDiffOn_convex hJ.convex hne
  have he : EqOn (time J (spatial l f)) (time I (spatial l f)) (J ×ˢ V) :=
    fun z hz => ((hl.hasTime z.1 (hj hz.1) z.2 (hv hz.2)).mono hj).derivWithin (hu _ hz.1)
  refine ⟨hl.continuous.mono (prod_mono hj hv),
    fun i t ht x hx => hl.hasSpace i t (hj ht) x (hv hx),?_,
    (hl.continuousTime.mono (prod_mono hj hv)).congr (fun _ hz => he hz)⟩
  intro t ht x hx
  rw [he (show (t,x) ∈ J ×ˢ V from ⟨ht,hx⟩)]
  exact (hl.hasTime t (hj ht) x (hv hx)).mono hj

end Curvature.Parameter
