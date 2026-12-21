import Curvature.Calculus.ClosedFlow.Joint

/-!
# Maximal solutions and continuation on a closed time interval

For `st:fm094-1:closed-flow`, a compact set of possible values at an
approached time gives a uniform neighbourhood of the diagonal in the
open evaluation domain. Rebase the solution at a nearby time to reach
the endpoint. This works from either direction.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Calculus.ClosedFlow
open Parabolic Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b s r : ℝ} {D : Set (ℝ × E)} {O K : Set E} {V : ℝ × E → E}
    {x : E} {I : Set ℝ} {z : ℝ → E}

theorem extend_endpoint (ho : IsOpen D) (hv : SpatialRegular ⊤ D V)
    (hz : Solution D V I z) (hs : s ∈ I) (he : z s = x) (hr : r ∈ closure I)
    (hk : IsCompact K) (hK : ∀ y ∈ K, (r,y) ∈ D) (hb : MapsTo z I K) :
    r ∈ flowTime D V s x := by
  let A := (fun p : ℝ × E => (r,p)) ⁻¹' flowDomain D V
  have ha : IsOpen A := (isOpen_flowDomain ho hv le_top).preimage
    (continuous_const.prodMk continuous_id)
  have he' : ({r} : Set ℝ) ×ˢ K ⊆ A := by
    rintro ⟨t,y⟩ ⟨(rfl : t = r),hy⟩
    exact (flow_initial ho hv le_top (hK y hy)).1
  obtain ⟨U,W,hU,_,hm,hW,hu⟩ := generalized_tube_lemma isCompact_singleton hk ha he'
  obtain ⟨t,ht,ht'⟩ := mem_closure_iff.mp hr U hU (hm (mem_singleton _))
  have hm' : r ∈ flowTime D V t (z t) := hu (show (t,z t) ∈ U ×ˢ W from ⟨ht,hW (hb ht')⟩)
  rw [← hz.flow_eq ho hv le_top hs he ht',
    (flow_reverse ho hv le_top (hz.subset_flowTime hs he ht')).1] at hm'
  exact hm'

def times (a b : ℝ) (O : Set E) (V : ℝ × E → E) (s : ℝ) (x : E) :=
  Icc a b ∩ flowTime (univ ×ˢ O) (clamp a b V) s x

def path (a b : ℝ) (O : Set E) (V : ℝ × E → E) (s : ℝ) (x : E) :=
  trajectory (univ ×ˢ O) (clamp a b V) s x

def domain (a b : ℝ) (O : Set E) (V : ℝ × E → E) (s : ℝ) :=
  strip a b (sliceDomain (univ ×ˢ O) (clamp a b V) s)

def eval (a b : ℝ) (O : Set E) (V : ℝ × E → E) (s : ℝ) :=
  sliceFlow (univ ×ˢ O) (clamp a b V) s

omit [FiniteDimensional ℝ E] in
theorem mem_domain : (r,x) ∈ domain a b O V s ↔ r ∈ times a b O V s x :=
  ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,trivial⟩,h.2⟩⟩

omit [FiniteDimensional ℝ E] in
theorem eval_eq (a b : ℝ) (O : Set E) (V : ℝ × E → E) (s r : ℝ) (x : E) :
    eval a b O V s (r,x) = path a b O V s x r := rfl

omit [FiniteDimensional ℝ E] in
theorem clamp_solution (hz : Solution (Icc a b ×ˢ O) V I z) :
    Solution (univ ×ˢ O) (clamp a b V) I z := by
  refine ⟨hz.nonempty,hz.interval,hz.cont,fun t ht => ⟨trivial,(hz.graph _ ht).2⟩,?_⟩
  intro _ t ht
  rw [clamp_eq (hz.graph t ht).1]
  exact hz.hasDerivWithinAt t ht

variable (hab : a < b) (ho : IsOpen O) (hv : ContDiffOn ℝ ∞ V (Icc a b ×ˢ O))

include hab ho hv

theorem maximal (hs : s ∈ Icc a b) (hx : x ∈ O) :
    MaximalSolution (Icc a b ×ˢ O) V s x (times a b O V s x) (path a b O V s x) := by
  have hu : IsOpen ((univ : Set ℝ) ×ˢ O) := isOpen_univ.prod ho
  have hw := clamp_spatial hab ho hv
  have h := (maximal_solution hu hw le_top (show (s,x) ∈ univ ×ˢ O from ⟨trivial,hx⟩)).2.2
  have hi : s ∈ times a b O V s x := ⟨hs,h.initial.1⟩
  have hc : (times a b O V s x).OrdConnected := ordConnected_Icc.inter h.solution.interval
  refine ⟨⟨⟨s,hi⟩,hc,h.solution.cont.mono inter_subset_right,
    fun t ht => ⟨ht.1,(h.solution.graph t ht.2).2⟩,?_⟩,⟨hi,h.initial.2⟩,?_⟩
  · intro _ t ht
    have H := h.solution.hasDerivWithinAt t ht.2
    rw [clamp_eq ht.1] at H
    exact H.mono inter_subset_right
  · intro J w hw' hs' he
    obtain ⟨hu',he'⟩ := h.extendsAll (clamp_solution hw') hs' he
    exact ⟨fun t ht => ⟨(hw'.graph t ht).1,hu' ht⟩,he'⟩

theorem time_open (s : ℝ) (x : E) :
    ∃ U, IsOpen U ∧ times a b O V s x = Icc a b ∩ U :=
  ⟨_,isOpen_flowTime (isOpen_univ.prod ho) (clamp_spatial hab ho hv) le_top s x,rfl⟩

theorem domain_open (s : ℝ) :
    ∃ U, IsOpen U ∧ domain a b O V s = (Icc a b ×ˢ univ) ∩ U :=
  ⟨_,isOpen_sliceDomain (isOpen_univ.prod ho) (clamp_spatial hab ho hv) le_top s,rfl⟩

theorem smooth_eval (s : ℝ) : ContDiffOn ℝ ∞ (eval a b O V s) (domain a b O V s) :=
  smooth_flow hab ho hv s

theorem continue_to (hz : Solution (Icc a b ×ˢ O) V I z) (hs : s ∈ I) (he : z s = x)
    (hr : r ∈ closure I) (hr' : r ∈ Icc a b) (hk : IsCompact K) (hK : K ⊆ O)
    (hb : MapsTo z I K) : r ∈ times a b O V s x :=
  ⟨hr',extend_endpoint (isOpen_univ.prod ho) (clamp_spatial hab ho hv) (clamp_solution hz)
    hs he hr hk (fun _ hy => ⟨trivial,hK hy⟩) hb⟩

theorem covers (hs : s ∈ Icc a b) (hx : x ∈ O) (hk : IsCompact K) (hK : K ⊆ O)
    (hb : MapsTo (path a b O V s x) (times a b O V s x) K) :
    Icc a b ⊆ times a b O V s x := by
  have h := maximal hab ho hv hs hx
  let J := times a b O V s x
  have hc : IsClosed J := by
    apply isClosed_of_closure_subset
    intro r hr
    exact continue_to hab ho hv h.solution h.initial.1 h.initial.2 hr
      (closure_minimal (show J ⊆ Icc a b from inter_subset_left) isClosed_Icc hr) hk hK hb
  obtain ⟨U,hU,he⟩ := time_open hab ho hv s x
  have hstep (r) (_hr : r ∈ Icc a b) :
      ∀ᶠ u in 𝓝[Icc a b] r, (r ∈ J → u ∈ J) ∧ (u ∈ J → r ∈ J) := by
    by_cases hJ : r ∈ J
    · have hJ' : r ∈ U := (show r ∈ Icc a b ∩ U from he ▸ hJ).2
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hJ')] with u hu hu'
      exact ⟨fun _ => he.symm.subset ⟨hu,hu'⟩,fun _ => hJ⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hJ)] with u hu
    exact ⟨fun hr => False.elim (hJ hr),fun hu' => False.elim (hu hu')⟩
  exact fun _ hr => isPreconnected_Icc.induction₂' (fun r u => r ∈ J → u ∈ J)
    hstep (fun _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁) hs hr h.initial.1

end Curvature.Calculus.ClosedFlow
