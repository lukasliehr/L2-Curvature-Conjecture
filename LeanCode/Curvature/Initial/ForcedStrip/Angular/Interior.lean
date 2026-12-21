import Curvature.Initial.ForcedStrip.Angular.Round
import Curvature.Initial.ForcedStrip.Angular.Mixed

/-!
# Variations of fields defined only on the joint interior

Definition 49.7 (`st:initial-angular:variations`). No extension across
a cap is needed to interpret the variations at interior points. For
fields admitting local extensions, the same operator is the one in
the closed-strip hypotheses.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)

open Manifold
open scoped Manifold

variable {F : Phase} {w : Sphere} {x : Ambient}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Sphere → Ambient → E}


theorem Phase.arc_field (d : Direction w)
    (hA : ContMDiffOn (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,E) ∞ (fun p => A p.2 p.1) F.interiorSet) :
    ContDiffOn ℝ ∞ (fun p : Ambient × ℝ => A (d.arc p.2) p.1)
      {p | p.1 ∈ F.inside (d.arc p.2)} := by
  let L : Ambient × ℝ → Ambient × Sphere := fun p => (p.1,d.arc p.2)
  have hc : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ d.arc :=
    d.arc_smooth.contMDiff.codRestrict_sphere (n := 2) fun t => (d.arc t).property
  have hl : ContMDiff 𝓘(ℝ,Ambient × ℝ) (𝓘(ℝ,Ambient).prod (𝓡 2)) ∞ L :=
    contDiff_fst.contMDiff.prodMk (hc.comp contDiff_snd.contMDiff)
  exact contMDiffOn_iff_contDiffOn.mp (hA.comp hl.contMDiffOn
    (mapsTo_preimage L F.interiorSet))

theorem S2.interior_variation (h : S2 F) (d : Direction w)
    (hA : ContMDiffOn (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,E) ∞ (fun p => A p.2 p.1) F.interiorSet)
    (hx : x ∈ F.inside w) (i : ℕ) :
    F.variation w d A i x = iteratedDeriv i (fun t => A (d.arc t) x) 0 := by
  let L : Ambient × ℝ → Ambient × Sphere := fun p => (p.1,d.arc p.2)
  have hc : Continuous L := continuous_fst.prodMk (d.arc_continuous.comp continuous_snd)
  have hh : (x,(0:ℝ)) ∈ L ⁻¹' F.interiorSet := by
    change x ∈ F.inside (d.arc 0)
    rwa [d.arc_zero]
  have ho := h.open_interior.preimage hc
  have ht := (Cap.smooth_along ho (Phase.arc_field d hA) i).continuousOn.continuousAt
    (ho.mem_nhds hh)
  have ha : ContinuousAt (fun y : Ambient => (y,(0:ℝ))) x :=
    (continuous_id.prodMk continuous_const).continuousAt
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (F.inside_dense w hx.1)
  exact (ht.comp (f := fun y : Ambient => (y,(0:ℝ))) ha).continuousWithinAt.tendsto.limUnder_eq

theorem S2.interior_round (h : S2 F) (d : Direction w)
    (hA : ContMDiffOn (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,E) ∞ (fun p => A p.2 p.1) F.interiorSet)
    (hx : x ∈ F.inside w) :
    F.variation w d A 1 x = AngularChain.d (fun z => A z x) w d.tangentVector ∧
    F.variation w d A 2 x =
      AngularChain.H (fun z => A z x) w d.tangentVector d.tangentVector := by
  have hL : ContMDiff (𝓡 2) (𝓘(ℝ,Ambient).prod (𝓡 2)) ∞ (fun z : Sphere => (x,z)) :=
    contMDiff_const.prodMk contMDiff_id
  have hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ (fun z => A z x) w :=
    (hA.contMDiffAt (h.open_interior.mem_nhds (show (x,w) ∈ F.interiorSet from hx))).comp w (hL w)
  rw [h.interior_variation d hA hx,h.interior_variation d hA hx]
  have hj := d.round_jet hz
  exact (Jet.of_smooth hj.smooth).eq hj .rfl

end Curvature.Initial.ForcedStrip
