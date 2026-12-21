import Curvature.Calculus.ClosedFlow.Charts
import Curvature.Calculus.ClosedFlow.Integral

/-!
# Closed-interval flow with a manifold parameter

For `st:fm094-1:closed-flow`, fixed-time evaluation is jointly smooth
up to every allowed time face. The differentiated integral equation
holds on an open neighbourhood of every initial position and
parameter in a local chart.
-/

open Filter Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Calculus.ClosedFlow
open Optical Parabolic

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace P] [ChartedSpace H P]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {a b s r : ℝ} {O : Set E} {V : ℝ × E × P → E} {x : E}
    (hab : a < b) (ho : IsOpen O) (hv : Regular H a b O V) (hs : s ∈ Icc a b)

local notation "S" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, H))
include hab ho hv hs

theorem parameter_flow [IsManifold 𝓘(ℝ, H) ∞ P] :
    (∃ U, IsOpen U ∧ paramDomain a b O V s = (Icc a b ×ˢ univ) ∩ U) ∧
    ContMDiffOn S 𝓘(ℝ, E) ∞ (paramEval a b O V s) (paramDomain a b O V s) := by
  let D := paramDomain a b O V s
  let B := Icc a b ×ˢ (univ : Set (E × P))
  have hl (z) (hz : z ∈ D) :
      z ∈ interior (Bᶜ ∪ D) ∧ ContMDiffWithinAt S 𝓘(ℝ, E) ∞ (paramEval a b O V s) D z := by
    let e := chartAt H z.2.2
    let W := augmented (chartField V e)
    let A := O ×ˢ e.target
    let L : ℝ × E × P → ℝ × E × H := fun q => (q.1,q.2.1,e q.2.2)
    have h₀ : z.2.2 ∈ e.source := mem_chart_source _ _
    have hid : ContMDiffAt S S ∞ (id : ℝ × E × P → ℝ × E × P) z := contMDiffAt_id
    have hc : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, H) ∞ e e.source := contMDiffOn_chart
    have hL : ContMDiffAt S 𝓘(ℝ, ℝ × E × H) ∞ L z :=
      hid.fst.prodMk_space (hid.snd.fst.prodMk_space
        ((hc.contMDiffAt (e.open_source.mem_nhds h₀)).comp z hid.snd.snd))
    have hm (q : ℝ × E × P) (hq : q.2.2 ∈ e.source) :
        (q ∈ D ↔ L q ∈ domain a b A W s) ∧
        (q ∈ D → paramEval a b O V s q = (eval a b A W s (L q)).1) := by
      have h := chart_comparison hab ho hv hs z.2.2 (e.map_source hq) q.2.1
      dsimp only at h
      rw [e.left_inv hq] at h
      exact ⟨(Set.ext_iff.mp h.1 _).trans mem_domain.symm,
        fun hh => (congrArg Prod.fst (h.2 q.1 hh)).symm⟩
    have hA : IsOpen A := ho.prod e.open_target
    have hw : ContDiffOn ℝ ∞ W (Icc a b ×ˢ A) := (hv z.2.2).prodMk contDiffOn_const
    have hsrc : ∀ᶠ q in 𝓝 z, q.2.2 ∈ e.source :=
      hid.snd.snd.continuousAt.eventually (e.open_source.eventually_mem h₀)
    constructor
    · obtain ⟨U,hU,hD⟩ := domain_open hab hA hw s
      have hu := (hD.subset ((hm z h₀).1.mp hz)).2
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hsrc,hL.continuousAt.eventually (hU.eventually_mem hu)] with q hq hu'
      refine or_iff_not_imp_left.mpr fun hh => (hm q hq).1.mpr (hD.symm.subset ?_)
      exact ⟨⟨(show q ∈ B by simpa using hh).1,trivial⟩,hu'⟩
    · let A' := D ∩ {q | q.2.2 ∈ e.source}
      have hz' : z ∈ A' := ⟨hz,h₀⟩
      have hD' : MapsTo L A' (domain a b A W s) := fun q hq => (hm q hq.2).1.mp hq.1
      have he := ((smooth_eval hab hA hw s).fst.contMDiffOn (L z) (hD' hz')).comp z
        (hL.contMDiffWithinAt (s := A')) hD'
      refine (he.congr (f₁ := paramEval a b O V s)
        (fun q hq => (hm q hq.2).2 hq.1) ((hm z h₀).2 hz)).mono_of_mem_nhdsWithin ?_
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hsrc)
  refine ⟨⟨interior (Bᶜ ∪ D),isOpen_interior,Set.ext fun z => ?_⟩,fun z hz => (hl z hz).2⟩
  exact ⟨fun hz => ⟨⟨hz.1,trivial⟩,(hl z hz).1⟩,
    fun hz => (interior_subset hz.2).resolve_left (not_not.mpr hz.1)⟩

/-- All orders in the initial position and the chart coordinates of
the parameter, with the original velocity as integrand. -/
theorem parameter_integral_jets (p : P) {y : H} (hy : y ∈ (chartAt H p).target)
    (hr : (r,x,(chartAt H p).symm y) ∈ paramDomain a b O V s) :
    let e := chartAt H p
    let Z := fun q : ℝ × E × H => paramEval a b O V s (q.1,q.2.1,e.symm q.2.2)
    let W := fun q : ℝ × E × H => V (q.1,Z q,e.symm q.2.2)
    ∃ U, IsOpen U ∧ (x,y) ∈ U ∧ U ⊆ O ×ˢ e.target ∧
      (∀ z ∈ U, ∀ t ∈ uIcc s r, (t,z.1,e.symm z.2) ∈ paramDomain a b O V s) ∧
      (∀ z ∈ U, Z (r,z) - z.1 = ∫ t in s..r, W (t,z)) ∧
      ∀ j : ℕ, ∀ z ∈ U, iteratedFDeriv ℝ j (fun u => Z (r,u) - u.1) z =
        ∫ t in s..r, spatialJet j W (t,z) := by
  let e := chartAt H p
  let A := O ×ˢ e.target
  let F := augmented (chartField V e)
  let Z := fun q : ℝ × E × H => paramEval a b O V s (q.1,q.2.1,e.symm q.2.2)
  let W := fun q : ℝ × E × H => V (q.1,Z q,e.symm q.2.2)
  have hA : IsOpen A := ho.prod e.open_target
  have hf : ContDiffOn ℝ ∞ F (Icc a b ×ˢ A) := (hv p).prodMk contDiffOn_const
  have hr' : r ∈ times a b A F s (x,y) :=
    (chart_comparison hab ho hv hs p hy x).1.subset hr
  obtain ⟨U,hU,hx,hsub,hD⟩ := flow_box hab hA hf hs hr'
  have hm (z) (hz : z ∈ U) (t) (ht : t ∈ uIcc s r) :
      t ∈ times a b O (parameterField V (e.symm z.2)) s z.1 :=
    (chart_comparison hab ho hv hs p (hsub hz).2 z.1).1.symm.subset
      (mem_domain.mp (hD ⟨ht,hz⟩))
  have hn (z) (hz : z ∈ U) := maximal hab ho (hv.fixed (e.symm z.2)) hs (hsub hz).1
  refine ⟨U,hU,hx,hsub,hm,integral_on_box (s := s) (r := r)
    (Z := Z) (W := W) (u := Prod.fst) hU ?_ (fun _ hz => (hn _ hz).initial.2) ?_⟩
  · have hc : ContDiffOn ℝ ∞ Z (uIcc s r ×ˢ U) := by
      refine ((smooth_eval hab hA hf s).fst.mono hD).congr ?_
      intro q hq
      exact (congrArg Prod.fst ((chart_comparison hab ho hv hs p
        (hsub hq.2).2 q.2.1).2 q.1 (hm _ hq.2 _ hq.1))).symm
    exact (hv p).comp (contDiffOn_fst.prodMk (hc.prodMk contDiffOn_snd.snd))
      (fun q hq => ⟨(hm _ hq.2 _ hq.1).1,((hn _ hq.2).solution.graph q.1
        (hm _ hq.2 _ hq.1)).2,(hsub hq.2).2⟩)
  intro z hz t ht
  exact ((hn z hz).solution.hasDerivWithinAt t (hm z hz t ht)).mono (hm z hz)

end Curvature.Calculus.ClosedFlow
