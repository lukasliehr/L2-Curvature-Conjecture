import Curvature.Optical.Flow.Slices
import Curvature.Optical.Flow.Smooth

/-!
# Lifting a trajectory by a constant parameter

Corollary 29.17, `st:optical:parameter-flow`, part06.tex lines 3817–3868.
For any single parameter chart, every interval of existence is preserved
by the lift and by projection back to a fixed parameter.
-/

open Filter Set Curvature.Parabolic
open scoped Topology ContDiff

noncomputable section

namespace Curvature.Optical

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace P]

def parameterSection (D : Set (ℝ × E × P)) (l : P) : Set (ℝ × E) :=
  {z | (z.1, z.2, l) ∈ D}

def parameterField (V : ℝ × E × P → E) (l : P) (z : ℝ × E) : E :=
  V (z.1, z.2, l)

def parameterDomain (D : Set (ℝ × E × P)) (V : ℝ × E × P → E) :
    Set (ℝ × ℝ × E × P) :=
  {z | z.1 ∈ flowTime (parameterSection D z.2.2.2) (parameterField V z.2.2.2) z.2.1 z.2.2.1}

def parameterFlow (D : Set (ℝ × E × P)) (V : ℝ × E × P → E) (z : ℝ × ℝ × E × P) : E :=
  flow (parameterSection D z.2.2.2) (parameterField V z.2.2.2) (z.1, z.2.1, z.2.2.1)

def augmentedDomain (D : Set (ℝ × E × P)) (e : OpenPartialHomeomorph P H) :
    Set (ℝ × E × H) :=
  {p | p.2.2 ∈ e.target ∧ (p.1, p.2.1, e.symm p.2.2) ∈ D}

def augmentedField (V : ℝ × E × P → E) (e : OpenPartialHomeomorph P H)
    (p : ℝ × E × H) : E × H :=
  (V (p.1, p.2.1, e.symm p.2.2), 0)

variable {D : Set (ℝ × E × P)} {V : ℝ × E × P → E}
    {e : OpenPartialHomeomorph P H} {l : P} {I : Set ℝ} {a : E} {s t : ℝ}

theorem Solution.lift {z : ℝ → E}
    (h : Solution (parameterSection D l) (parameterField V l) I z) (hl : l ∈ e.source) :
    Solution (augmentedDomain D e) (augmentedField V e) I (fun t => (z t, e l)) where
  nonempty := h.nonempty
  interval := h.interval
  cont := h.cont.prodMk continuousOn_const
  graph t ht := ⟨e.map_source hl, by rw [e.left_inv hl]; exact h.graph t ht⟩
  deriv _ t ht := by
    change HasDerivWithinAt _ (V (t, z t, e.symm (e l)), (0 : H)) _ _
    rw [e.left_inv hl]
    exact (h.hasDerivWithinAt t ht).prodMk (hasDerivAt_const t (e l)).hasDerivWithinAt

theorem Solution.constant_parameter {z : ℝ → E × H}
    (h : Solution (augmentedDomain D e) (augmentedField V e) I z) (hs : s ∈ I)
    (ht : t ∈ I) : (z t).2 = (z s).2 := by
  have hd (u : ℝ) (hu : u ∈ I) :
      HasDerivWithinAt (fun r => (z r).2) (0 : H) I u :=
    (ContinuousLinearMap.snd ℝ E H).hasFDerivAt.comp_hasDerivWithinAt u
      (h.hasDerivWithinAt u hu)
  have he := h.interval.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : H)) hd (C := 0) (fun _ _ => by simp) hs ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using he))

theorem Solution.project {z : ℝ → E × H}
    (h : Solution (augmentedDomain D e) (augmentedField V e) I z) (hl : l ∈ e.source)
    (hs : s ∈ I) (he : (z s).2 = e l) :
    Solution (parameterSection D l) (parameterField V l) I (fun t => (z t).1) := by
  have hpar (t : ℝ) (ht : t ∈ I) : e.symm (z t).2 = l := by
    rw [h.constant_parameter hs ht, he, e.left_inv hl]
  refine ⟨h.nonempty, h.interval, h.cont.fst, ?_, ?_⟩
  · intro t ht
    have hg : (t, (z t).1, e.symm (z t).2) ∈ D := (h.graph t ht).2
    rwa [hpar t ht] at hg
  · intro _ t ht
    have hd : HasDerivWithinAt (fun r => (z r).1) (V (t, (z t).1, e.symm (z t).2)) I t :=
      (ContinuousLinearMap.fst ℝ E H).hasFDerivAt.comp_hasDerivWithinAt t
        (h.hasDerivWithinAt t ht)
    rw [hpar t ht] at hd
    exact hd

theorem parameter_time_eq (hl : l ∈ e.source) (D : Set (ℝ × E × P)) (V : ℝ × E × P → E)
    (s : ℝ) (a : E) :
    flowTime (parameterSection D l) (parameterField V l) s a =
    flowTime (augmentedDomain D e) (augmentedField V e) s (a, e l) := by
  ext t
  constructor
  · rintro ⟨I, z, h, hs, he, ht⟩
    exact ⟨I, _, h.lift hl, hs, Prod.ext he rfl, ht⟩
  · rintro ⟨I, z, h, hs, he, ht⟩
    exact ⟨I, _, h.project hl hs (congrArg Prod.snd he), hs, congrArg Prod.fst he, ht⟩

theorem parameter_flow_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    (hD : IsOpen (augmentedDomain D e))
    (hV : ContDiffOn ℝ ∞ (augmentedField V e) (augmentedDomain D e)) (hl : l ∈ e.source)
    (ht : (t, s, a, l) ∈ parameterDomain D V) :
    parameterFlow D V (t, s, a, l) =
      (flow (augmentedDomain D e) (augmentedField V e) (t, s, a, e l)).1 := by
  change t ∈ flowTime (parameterSection D l) (parameterField V l) s a at ht
  have hw := ht.choose_spec.choose_spec
  have h := (hw.1.lift hl).flow_eq hD (spatialRegular_of_smooth hD hV) le_top hw.2.1
    (show (ht.choose_spec.choose s, e l) = (a, e l) from Prod.ext hw.2.2.1 rfl) hw.2.2.2
  change flow (parameterSection D l) (parameterField V l) (t, s, a) = _
  unfold flow
  dsimp only
  rw [dif_pos ht]
  exact (congrArg Prod.fst h).symm

end Curvature.Optical
