import Curvature.Geometry.ParameterRegularity.Along
import Curvature.Geometry.ParameterRegularity.Composition

/-!
# Calculus on parameter boxes

Definition 10.44 and Lemma 10.46 (`st:fd010-1:parameter-regularity`,
`st:fd010-1:parameter-calculus`). The time derivative can be taken from
the allowed side at each included endpoint. Smooth ambient components
supply the hypotheses by restricting a single open neighbourhood.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parameter
open Sobolev (Domain axis)

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} {U : Set (Domain d)} {f : ℝ × Domain d → E} {t : ℝ} {x : Domain d}
    {D : Set (ℝ × Domain d)}

theorem Regular.right_time (h : Regular I U f) (ht : t ∈ I) (hx : x ∈ U)
    {b : ℝ} (hb : b ∈ I) (htb : t < b) (l : List (Fin d)) :
    HasDerivWithinAt (fun s => spatial l f (s,x)) (time I (spatial l f) (t,x)) (Ioi t) t :=
  ((h.level l).hasTime t ht x hx).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioc_mem_nhdsGT htb) (Ioc_subset_Icc_self.trans (h.interval.out ht hb)))

theorem Regular.left_time (h : Regular I U f) (ht : t ∈ I) (hx : x ∈ U)
    {a : ℝ} (ha : a ∈ I) (hat : a < t) (l : List (Fin d)) :
    HasDerivWithinAt (fun s => spatial l f (s,x)) (time I (spatial l f) (t,x)) (Iio t) t :=
  ((h.level l).hasTime t ht x hx).mono_of_mem_nhdsWithin
    (mem_of_superset (Ico_mem_nhdsLT hat) (Ico_subset_Icc_self.trans (h.interval.out ha ht)))

private theorem word_smooth (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (l : List (Fin d)) : ContDiffOn ℝ ∞ (spatial l f) D := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    have hd := ih.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
    refine (hd.clm_apply (contDiffOn_const (c := (0,axis i)))).congr ?_
    intro z hz
    rw [spatial_cons,← part_space]
    exact ((ih.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).lineDeriv_eq_fderiv

theorem Regular.of_smooth (hI : I.OrdConnected) (hne : (interior I).Nonempty) (hU : IsOpen U)
    (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) (hs : I ×ˢ U ⊆ D) : Regular I U f := by
  refine ⟨hI,hne,hU,fun l => ?_⟩
  have hc := word_smooth ho hf l
  have hd (t) (ht : t ∈ I) (x) (hx : x ∈ U) :=
    ((hc.contDiffAt (ho.mem_nhds (hs (show (t,x) ∈ I ×ˢ U from ⟨ht,hx⟩)))).differentiableAt (by simp)).hasFDerivAt
  have ht (t) (ht : t ∈ I) (x) (hx : x ∈ U) :
      HasDerivWithinAt (fun s => spatial l f (s,x))
        (fderiv ℝ (spatial l f) (t,x) (1,0)) I t :=
    ((hd t ht x hx).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).hasDerivWithinAt
  have hu := uniqueDiffOn_convex hI.convex hne
  refine ⟨hc.continuousOn.mono hs,?_,?_,?_⟩
  · intro i t ht x hx
    have hh := (line_space_iff (f := spatial l f) (x := (t,x)) i _).mp
      ((hd t ht x hx).hasLineDerivAt (0,axis i))
    rw [show Parameter.space i (spatial l f) (t,x) = _ from hh.lineDeriv]
    exact hh
  · intro t h x hx
    have he := ht t h x hx
    rw [time,he.derivWithin (hu _ h)]
    exact he
  · exact (((hc.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply
      (continuousOn_const (c := ((1:ℝ),(0:Domain d))))).mono hs).congr
        fun z hz => (ht _ hz.1 _ hz.2).derivWithin (hu _ hz.1)

theorem OnBoxes.of_smooth (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) : OnBoxes D f :=
  fun _ _ hI hne hU => Regular.of_smooth hI hne hU ho hf

theorem OnBoxes.comp {V : Set E} {Φ : E → F} (h : OnBoxes D f) (ho : IsOpen V)
    (hΦ : ContDiffOn ℝ ∞ Φ V) (hm : MapsTo f D V) : OnBoxes D (Φ ∘ f) :=
  fun _ _ hI hne hU hs => (h _ _ hI hne hU hs).comp ho hΦ (hm.mono_left hs)

/-- Joint C¹ is asserted on the interior. Commutation and smooth
postcomposition include both allowed time ends. -/
theorem parameter_calculus [CompleteSpace E] (h : Regular I U f) :
    ContDiffOn ℝ 1 f (interior I ×ˢ U) ∧
    (∀ l, EqOn (spatial l (time I f)) (time I (spatial l f)) (I ×ˢ U)) ∧
    ∀ {V : Set E} {Φ : E → F}, IsOpen V → ContDiffOn ℝ ∞ Φ V →
      MapsTo f (I ×ˢ U) V → Regular I U (Φ ∘ f) :=
  ⟨h.joint,h.commute,fun ho hΦ hm => h.comp ho hΦ hm⟩

end Curvature.Parameter
