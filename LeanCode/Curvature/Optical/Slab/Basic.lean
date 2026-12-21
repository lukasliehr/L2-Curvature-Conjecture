import Curvature.Geometry.CapJets
import Curvature.Analysis.TimeDerivative

/-!
# Smooth extensions across time faces

Definition 29.18 (`st:optical-b:setting`). A single open extension
at each point witnesses smoothness at every order. The total
representative of the original function is used only at times in I.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.Slab

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I : Set ℝ} {f g : ℝ × E → F} {z : ℝ × E} {t : ℝ}

/-- The permitted side of a time face in a parameter chart. -/
def side (I : Set ℝ) (E : Type*) : Set (ℝ × E) := I ×ˢ univ

/-- A smooth open representative with agreement as a relative germ. -/
def Germ (I : Set ℝ) (f : ℝ × E → F) (z : ℝ × E) : Prop :=
  ∃ (U : Set (ℝ × E)) (g : ℝ × E → F), IsOpen U ∧ z ∈ U ∧
    ContDiffOn ℝ ∞ g U ∧ g =ᶠ[𝓝[side I E] z] f

def Smooth (I : Set ℝ) (f : ℝ × E → F) : Prop :=
  ∀ z ∈ side I E, Germ I f z

theorem Germ.open_extension (h : Germ I f z) :
    ∃ (U : Set (ℝ × E)) (g : ℝ × E → F), IsOpen U ∧ z ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ EqOn g f (side I E ∩ U) := by
  obtain ⟨U,g,ho,hz,hg,he⟩ := h
  obtain ⟨V,hV,hv,hz'⟩ := mem_nhds_iff.mp
    (show {y | y ∈ side I E → g y = f y} ∈ 𝓝 z from
      eventually_nhdsWithin_iff.mp he)
  exact ⟨U ∩ V,g,ho.inter hv,⟨hz,hz'⟩,hg.mono inter_subset_left,
    fun _ hy => hV hy.2.2 hy.1⟩

theorem germ_iff :
    Germ I f z ↔ ∃ (U : Set (ℝ × E)) (g : ℝ × E → F), IsOpen U ∧ z ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ EqOn g f (side I E ∩ U) := by
  refine ⟨Germ.open_extension,?_⟩
  rintro ⟨U,g,ho,hz,hg,he⟩
  refine ⟨U,g,ho,hz,hg,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)]
    with y hy hy' using he ⟨hy,hy'⟩

theorem Germ.congr (h : Germ I f z) (he : f =ᶠ[𝓝[side I E] z] g) : Germ I g z := by
  obtain ⟨U,h',ho,hz,hh,he'⟩ := h
  exact ⟨U,h',ho,hz,hh,he'.trans he⟩

theorem Germ.regular (h : Germ I f z) (hz : z ∈ side I E) :
    ContDiffWithinAt ℝ ∞ f (side I E) z := by
  obtain ⟨U,g,ho,hz',hg,he⟩ := h
  exact (hg.contDiffAt (ho.mem_nhds hz')).contDiffWithinAt.congr_of_eventuallyEq_of_mem he.symm hz

theorem Germ.precomp {D : Set (ℝ × G)} {a : ℝ × G → ℝ × E} {p : ℝ × G}
    (h : Germ I f (a p)) (ho : IsOpen D) (hp : p ∈ D) (ha : ContDiffOn ℝ ∞ a D)
    (hm : MapsTo a (side I G) (side I E)) : Germ I (f ∘ a) p := by
  obtain ⟨U,g,hU,hp',hg,he⟩ := h
  have hh := ha.continuousOn.continuousAt (ho.mem_nhds hp)
  refine ⟨D ∩ a ⁻¹' U,g ∘ a,ha.continuousOn.isOpen_inter_preimage ho hU,⟨hp,hp'⟩,
    hg.comp (ha.mono inter_subset_left) (fun _ hx => hx.2),?_⟩
  exact he.comp_tendsto (hh.continuousWithinAt.tendsto_nhdsWithin hm)

theorem Germ.postcomp {D : Set F} {a : F → G} (h : Germ I f z) (hz : z ∈ side I E)
    (ho : IsOpen D) (hp : f z ∈ D) (ha : ContDiffOn ℝ ∞ a D) : Germ I (a ∘ f) z := by
  obtain ⟨U,g,hU,hz',hg,he⟩ := h
  exact ⟨U ∩ g ⁻¹' D,a ∘ g,hg.continuousOn.isOpen_inter_preimage hU ho,
    ⟨hz',show g z ∈ D by rwa [he.eq_of_nhdsWithin hz]⟩,
    ha.comp (hg.mono inter_subset_left) (fun _ hx => hx.2),he.fun_comp a⟩

theorem unique (hc : I.OrdConnected) (hn : I.Nontrivial) :
    UniqueDiffOn ℝ (side I E) := (Time.uniqueDiff hc hn).prod uniqueDiffOn_univ

theorem ambient_jet (hc : I.OrdConnected) (hn : I.Nontrivial) (hz : z ∈ side I E)
    (hg : ContDiffAt ℝ ∞ g z) (he : g =ᶠ[𝓝[side I E] z] f) (j : ℕ) :
    iteratedFDerivWithin ℝ j f (side I E) z = iteratedFDeriv ℝ j g z := by
  have hj := hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  exact (he.symm.iteratedFDerivWithin_eq (he.symm.eq_of_nhdsWithin hz) j).trans
    (iteratedFDerivWithin_eq_iteratedFDeriv (unique hc hn) hj hz)

/-- Equality of the entire ambient jets. Each slot may point either
inwards or outwards, including when z is on either of the time faces. -/
theorem jets_unique {k : ℝ × E → F} (hc : I.OrdConnected) (hn : I.Nontrivial)
    (hz : z ∈ side I E) (hg : ContDiffAt ℝ ∞ g z) (hk : ContDiffAt ℝ ∞ k z)
    (he : g =ᶠ[𝓝[side I E] z] f) (he' : k =ᶠ[𝓝[side I E] z] f) (j : ℕ) :
    iteratedFDeriv ℝ j g z = iteratedFDeriv ℝ j k z :=
  ambientJet_eq (unique hc hn) hz hg hk (he.trans he'.symm) j

theorem time_jet {x : E} (hc : I.OrdConnected) (hn : I.Nontrivial) (ht : t ∈ I)
    (hg : ContDiffAt ℝ ∞ g (t,x)) (he : g =ᶠ[𝓝[side I E] (t,x)] f) (j : ℕ) :
    iteratedDerivWithin j (fun s => f (s,x)) I t = iteratedDeriv j (fun s => g (s,x)) t := by
  have hm : MapsTo (fun s => (s,x)) I (side I E) := fun _ hs => ⟨hs,mem_univ _⟩
  have hh : (fun s => g (s,x)) =ᶠ[𝓝[I] t] fun s => f (s,x) :=
    he.comp_tendsto ((continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin hm)
  have hd : ContDiffAt ℝ ∞ (fun s => g (s,x)) t :=
    hg.comp t (contDiffAt_id.prodMk contDiffAt_const)
  exact (hh.symm.iteratedDerivWithin_eq (n := j) (hh.symm.eq_of_nhdsWithin ht)).trans
    (iteratedDerivWithin_eq_iteratedDeriv (Time.uniqueDiff hc hn)
      (hd.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) ht)

namespace Smooth

variable (h : Smooth I f)
include h

theorem smooth : ContDiffOn ℝ ∞ f (I ×ˢ univ) := fun z hz => (h z hz).regular hz

theorem spatial (ht : t ∈ I) : ContDiff ℝ ∞ (fun x => f (t,x)) :=
  contDiffOn_univ.mp (h.smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hx => ⟨ht,hx⟩)

theorem time (x : E) : ContDiffOn ℝ ∞ (fun s => f (s,x)) I :=
  h.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hs => ⟨hs,mem_univ _⟩

theorem derivative (ht : t ∈ I) (x : E) :
    HasDerivWithinAt (fun s => f (s,x)) (derivWithin (fun s => f (s,x)) I t) I t :=
  ((h.time x).differentiableOn (by simp) _ ht).hasDerivWithinAt

theorem successive (hc : I.OrdConnected) (hn : I.Nontrivial) (x : E) :
    Time.IsJet I ⊤ (fun s => f (s,x))
      (fun j => iteratedDerivWithin j (fun s => f (s,x)) I) := by
  have hu := Time.uniqueDiff hc hn
  obtain ⟨V,hV⟩ := (Time.contDiffOn_iff_jet (r := ⊤) hu).mp (h.time x)
  refine ⟨by simp [Set.EqOn],fun j hj => ?_,fun j _ s hs => ?_⟩
  · exact (hV.continuous j hj).congr (hV.eq_iterated hu j hj).symm
  · rw [← hV.eq_iterated hu (j+1) le_top hs]
    exact (hV.derivative j (by simp) _ hs).congr_of_mem (hV.eq_iterated hu j le_top).symm hs

end Smooth
end Curvature.Optical.Slab
