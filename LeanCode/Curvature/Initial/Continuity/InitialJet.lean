import Curvature.Initial.Continuity.Jets

/-!
# Local inverses beyond a singleton prefix

For Definition 45.1(A3), `st:initial-cont:setting`, the parent
speed need only be positive near the chosen point. Use a scalar
implicit graph locally in that open region. The same differentiation
formula then gives the one-sided limits of all Cartesian words.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity.Prefix
open Parabolic.Graph
open Sobolev (directional)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} {f dt : Label → ℝ} {w : Label} (h : Prefix b f dt)

theorem local_inverse (hw : w ∈ strip (Ioo (-2) h.cap)) (hp : 0 < dt w) :
    ∃ (J : Set Label) (U : Set Ambient) (L : Ambient → Label),
      IsOpen J ∧ w ∈ J ∧ J ⊆ box h.cap ∧ (∀ z ∈ J, dt z ≠ 0) ∧
      IsOpen U ∧ MapsTo (Φ f) J U ∧ MapsTo L U (box h.cap) ∧ ContDiffOn ℝ ∞ L U ∧
      EqOn (L ∘ Φ f) id J := by
  let I := Ioo (-2) h.cap
  have hh : strip I ⊆ box h.cap := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have ho : IsOpen (strip I) := isOpen_Ioo.prod isOpen_univ
  have hres : ContDiffOn ℝ ∞ (residual f) (univ ×ˢ I) :=
    ((h.smooth.mono hh).comp (contDiffOn_snd.prodMk
      (horizontal.contDiff.comp_contDiffOn contDiffOn_fst)) (fun _ hz => ⟨hz.2,mem_univ _⟩)).sub
        (vertical.contDiff.comp_contDiffOn contDiffOn_fst)
  have he : speed f w = dt w :=
    ((h.deriv w.1 (Ioo_subset_Icc_self hw.1) w.2).hasDerivAt (Icc_mem_nhds hw.1.1 hw.1.2)).deriv
  obtain ⟨U,V,φ,hU,hx,hV,ht,hi,hφ,hc,_,hg,_⟩ :=
    scalar_implicit (isOpen_univ.prod isOpen_Ioo) hres
      (show (Φ f w,w.1) ∈ (univ : Set Ambient) ×ˢ I from ⟨trivial,hw.1⟩)
      (residual_Φ f w) (((residual_time f w).trans he).trans_ne hp.ne')
  have hj : ∀ᶠ z in 𝓝 w, z ∈ strip I ∧ 0 < dt z ∧ Φ f z ∈ U ∧ z.1 ∈ V :=
    (ho.eventually_mem hw).and
      (((h.smooth_dt.continuousOn.mono hh).continuousAt (ho.mem_nhds hw)).eventually
        (lt_mem_nhds hp) |>.and (((h.graph_smooth.continuousOn.mono hh).continuousAt
          (ho.mem_nhds hw)).eventually (hU.eventually_mem hx) |>.and
            (continuous_fst.continuousAt.eventually (hV.eventually_mem ht))))
  obtain ⟨J,hJ,hopen,hwJ⟩ := mem_nhds_iff.mp hj
  refine ⟨J,U,fun x => (φ x,horizontal x),hopen,hwJ,fun _ hz => hh (hJ hz).1,
    fun _ hz => (hJ hz).2.1.ne',hU,fun _ hz => (hJ hz).2.2.1,?_,
    hc.prodMk horizontal.contDiff.contDiffOn,?_⟩
  · intro x hu
    exact hh ⟨(hi (show (x,φ x) ∈ U ×ˢ V from ⟨hu,hφ hu⟩)).2,trivial⟩
  intro z hz
  exact Prod.ext ((hg _ (hJ hz).2.2.1 _ (hJ hz).2.2.2).mp (residual_Φ f z)).symm
    (horizontal_Φ f z)

theorem extension_limit (hw : w ∈ box b) {V : Label → E}
    (hv : ContDiffOn ℝ ∞ V (box h.cap)) (l : List Ambient) :
    let I := strip (Ioo (-2) h.cap)
    Tendsto (jet h.cap f dt V l) (𝓝[I] w) (𝓝 (jet h.cap f dt V l w)) ∧
      ∀ᶠ z in 𝓝[I] w, ∃ L : Ambient → Label,
        ContDiffAt ℝ ∞ L (Φ f z) ∧ (L ∘ Φ f) =ᶠ[𝓝 z] id ∧
        jet h.cap f dt V l z = directional l (V ∘ L) (Φ f z) := by
  refine ⟨(h.smooth_jet hw (hv _ (box_mono h.le_cap hw)) l).continuousWithinAt.mono
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl),?_⟩
  filter_upwards [self_mem_nhdsWithin,h.speed_near hw] with z hz hp
  obtain ⟨J,U,L,hj,hz',hi,hp',ho,hm,hl,hs,he⟩ := h.local_inverse hz hp
  refine ⟨L,hs.contDiffAt (ho.mem_nhds (hm hz')),he.eventuallyEq_of_mem (hj.mem_nhds hz'),?_⟩
  exact h.transfer hj hi hp' ho (hv.comp hs hl) hm
    (fun x hx => (congrArg V (he hx)).symm) l hz'

end Curvature.Initial.Continuity.Prefix
