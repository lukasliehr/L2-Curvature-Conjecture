import Curvature.Initial.ForcedStrip.Cap.Joint
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Great-circle derivatives at fixed ambient points

In `st:initial-angular:setting` (P1,Q), on the joint interior
the angular jet is computed directly by differentiation. At
a face the interior values determine the jet uniquely. Every
local smooth extension gives that same value.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip

open Angular (Sphere)
open Parabolic.Graph (Ambient)

namespace Direction
variable {w : Sphere} (d : Direction w)

@[simp] theorem arc_zero : d.arc 0 = w := by
  apply Subtype.ext
  simp [arc,Angular.greatCircle]

theorem arc_smooth : ContDiff ℝ ∞ (fun t => (d.arc t).val) :=
  Angular.greatCircle_smooth w d.e d.unit d.tangent

theorem arc_continuous : Continuous d.arc := d.arc_smooth.continuous.subtype_mk _

end Direction

namespace Cap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def along (i : ℕ) (u : Ambient × ℝ → E) (z : Ambient × ℝ) :=
  iteratedDeriv i (fun t => u (z.1,t)) z.2

theorem smooth_along {O : Set (Ambient × ℝ)} (ho : IsOpen O)
    {u : Ambient × ℝ → E} (hu : ContDiffOn ℝ ∞ u O) (i : ℕ) :
    ContDiffOn ℝ ∞ (along i u) O := by
  induction i with
  | zero =>
    change ContDiffOn ℝ ∞ (fun z => iteratedDeriv 0 (fun t => u (z.1,t)) z.2) O
    simpa only [iteratedDeriv_zero] using hu
  | succ i ih =>
    refine ((ih.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := ((0:Ambient),(1:ℝ))))).congr ?_
    intro z hz
    have hd := (ih.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have hc := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
    change iteratedDeriv (i+1) (fun t => u (z.1,t)) z.2 = _
    rw [iteratedDeriv_succ]
    exact (hd.hasFDerivAt.comp_hasDerivAt z.2 hc).deriv

variable {F : Phase} {w : Sphere} {A : Sphere → Ambient → E} (d : Direction w)
    {O : Set (Ambient × Ambient)} {u : Ambient × Ambient → E}

def sectionAt (w : Sphere) (O : Set (Ambient × Ambient)) :=
  {y : Ambient | (y,w.val) ∈ O}

theorem open_section (w : Sphere) (ho : IsOpen O) : IsOpen (sectionAt w O) :=
  ho.preimage (continuous_id.prodMk continuous_const)

def arcJet (d : Direction w) (u : Ambient × Ambient → E) (i : ℕ) (y : Ambient) :=
  iteratedDeriv i (fun t => u (y,(d.arc t).val)) 0

theorem smooth_arcJet (ho : IsOpen O) (hu : ContDiffOn ℝ ∞ u O) (i : ℕ) :
    ContDiffOn ℝ ∞ (arcJet d u i) (sectionAt w O) := by
  let L : Ambient × ℝ → Ambient × Ambient := fun z => (z.1,(d.arc z.2).val)
  have hc : ContDiff ℝ ∞ L := contDiff_fst.prodMk (d.arc_smooth.comp contDiff_snd)
  have hs := smooth_along (ho.preimage hc.continuous)
    (hu.comp hc.contDiffOn (mapsTo_preimage _ _)) i
  have hm : MapsTo (fun y : Ambient => (y,(0:ℝ))) (sectionAt w O) (L ⁻¹' O) := by
    intro y hy
    change (y,(d.arc 0).val) ∈ O
    rw [d.arc_zero]
    exact hy
  exact hs.comp (contDiffOn_id.prodMk contDiffOn_const) hm

theorem interior_jet (h : S2 F) (ho : IsOpen O)
    (he : ∀ z y, y ∈ F.S z → (y,z.val) ∈ O → u (y,z.val) = A z y)
    (i : ℕ) {y : Ambient} (hy : y ∈ F.inside w) (hyO : (y,w.val) ∈ O) :
    arcJet d u i y = iteratedDeriv i (fun t => A (d.arc t) y) 0 := by
  have hh : (y,d.arc 0) ∈ F.interiorSet := by rw [d.arc_zero]; exact hy
  have hh' : (y,(d.arc 0).val) ∈ O := by rw [d.arc_zero]; exact hyO
  refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
  have h₁ : Continuous (fun t => (y,d.arc t)) := continuous_const.prodMk d.arc_continuous
  have h₂ : Continuous (fun t => (y,(d.arc t).val)) := continuous_const.prodMk d.arc_smooth.continuous
  filter_upwards [h₁.continuousAt.preimage_mem_nhds (h.open_interior.mem_nhds hh),
    h₂.continuousAt.preimage_mem_nhds (ho.mem_nhds hh')] with t ht ht'
  exact he _ _ (show (y,d.arc t) ∈ F.interiorSet from ht).1 ht'

theorem variation_eq_arcJet (h : S2 F) (ho : IsOpen O) (hu : ContDiffOn ℝ ∞ u O)
    (he : ∀ z y, y ∈ F.S z → (y,z.val) ∈ O → u (y,z.val) = A z y)
    (i : ℕ) {x : Ambient} (hx : x ∈ F.S w) (hxO : (x,w.val) ∈ O) :
    F.variation w d A i x = arcJet d u i x := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (F.inside_dense w hx)
  have ho' := open_section w ho
  have hc := ((smooth_arcJet d ho hu i).contDiffAt (ho'.mem_nhds hxO)).continuousAt
  have ht : Tendsto (arcJet d u i) (𝓝[F.inside w] x) (𝓝 (arcJet d u i x)) :=
    hc.continuousWithinAt
  have he' : arcJet d u i =ᶠ[𝓝[F.inside w] x]
      (fun y => iteratedDeriv i (fun t => A (d.arc t) y) 0) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho'.mem_nhds hxO)]
      with y hy hy' using interior_jet d h ho he i hy hy'
  exact (ht.congr' he').limUnder_eq

end Cap

namespace JointRegular
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Phase} {A : Sphere → Ambient → E} {w : Sphere}

theorem variation (hA : JointRegular F A) (h : S2 F) (d : Direction w) (i : ℕ) :
    Regular (F.S w) (F.variation w d A i) := by
  intro x hx
  obtain ⟨O,u,ho,hxO,hu,he⟩ := hA w x hx
  exact ⟨Cap.sectionAt w O,Cap.arcJet d u i,Cap.open_section w ho,hxO,
    Cap.smooth_arcJet d ho hu i,fun _ hy =>
      (Cap.variation_eq_arcJet d h ho hu he i hy.2 hy.1).symm⟩

theorem variation_inside (hA : JointRegular F A) (h : S2 F) (d : Direction w) (i : ℕ)
    {x : Ambient} (hx : x ∈ F.inside w) :
    F.variation w d A i x = iteratedDeriv i (fun t => A (d.arc t) x) 0 := by
  obtain ⟨O,u,ho,hxO,hu,he⟩ := hA w x hx.1
  exact (Cap.variation_eq_arcJet d h ho hu he i hx.1 hxO).trans
    (Cap.interior_jet d h ho he i hx hxO)

end JointRegular
end Curvature.Initial.ForcedStrip
