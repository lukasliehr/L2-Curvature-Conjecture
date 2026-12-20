import Curvature.Optical.Flow.Joint

/-!
# Fixed initial times and inverse flow maps

Lemma 29.16, `st:optical:maximal-flow`, part06.tex lines 3708–3815.
All spatial derivatives, as well as their time derivatives, are transferred
from one compact-interval family on an open neighbourhood of each point.
-/

open Filter Set Curvature.Parabolic
open scoped Topology ContDiff

noncomputable section

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sliceDomain (U : Set (ℝ × E)) (V : ℝ × E → E) (s : ℝ) : Set (ℝ × E) :=
  {p | p.1 ∈ flowTime U V s p.2}

def sliceFlow (U : Set (ℝ × E)) (V : ℝ × E → E) (s : ℝ) (p : ℝ × E) : E :=
  flow U V (p.1, s, p.2)

def sliceVelocity (U : Set (ℝ × E)) (V : ℝ × E → E) (s : ℝ) (p : ℝ × E) : E :=
  V (p.1, sliceFlow U V s p)

def stateDomain (U : Set (ℝ × E)) (V : ℝ × E → E) (t s : ℝ) : Set E :=
  {x | t ∈ flowTime U V s x}

def stateMap (U : Set (ℝ × E)) (V : ℝ × E → E) (t s : ℝ) (x : E) : E :=
  flow U V (t, s, x)

variable {U : Set (ℝ × E)} {V : ℝ × E → E} {k : ℕ∞}

private theorem jet_eqOn {A : Set (ℝ × E)} {f g : ℝ × E → E} (hA : IsOpen A)
    (he : EqOn f g A) (j : ℕ) : EqOn (spatialJet j f) (spatialJet j g) A := by
  intro p hp
  have he' : (fun x => f (p.1, x)) =ᶠ[𝓝 p.2] fun x => g (p.1, x) :=
    (he.eventuallyEq_of_mem (hA.mem_nhds hp)).comp_tendsto
      (g := fun x => (p.1, x)) (continuous_const.prodMk continuous_id).continuousAt
  exact (he'.iteratedFDeriv ℝ j).self_of_nhds

private theorem local_spatial {f : ℝ × E → E}
    (h : ∀ p ∈ U, ∃ A g, IsOpen A ∧ p ∈ A ∧ EqOn f g A ∧ SpatialRegular k A g) :
    SpatialRegular k U f where
  cont p hp := by
    obtain ⟨A, g, hA, hm, he, hg⟩ := h p hp
    exact ((hg.cont.congr he p hm).continuousAt (hA.mem_nhds hm)).continuousWithinAt
  continuous_jet j hj p hp := by
    obtain ⟨A, g, hA, hm, he, hg⟩ := h p hp
    exact (((hg.continuous_jet j hj).congr (jet_eqOn hA he j) p hm).continuousAt
      (hA.mem_nhds hm)).continuousWithinAt
  diff_jet j hj p hp := by
    obtain ⟨A, g, hA, hm, he, hg⟩ := h p hp
    have he' : (fun x => f (p.1, x)) =ᶠ[𝓝 p.2] fun x => g (p.1, x) :=
      (he.eventuallyEq_of_mem (hA.mem_nhds hm)).comp_tendsto
        (g := fun x => (p.1, x)) (continuous_const.prodMk continuous_id).continuousAt
    exact (hg.diff_jet j hj p hm).congr_of_eventuallyEq (he'.iteratedFDeriv ℝ j)

private theorem spatial_restrict {A : Set (ℝ × E)} {f : ℝ × E → E}
    (h : SpatialRegular k U f) (ha : A ⊆ U) : SpatialRegular k A f where
  cont := h.cont.mono ha
  continuous_jet j hj := (h.continuous_jet j hj).mono ha
  diff_jet j hj p hp := h.diff_jet j hj p (ha hp)

variable [FiniteDimensional ℝ E] (hU : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)

include hU hv hk

theorem isOpen_sliceDomain (s : ℝ) : IsOpen (sliceDomain U V s) :=
  (isOpen_flowDomain hU hv hk).preimage
    (show Continuous (fun p : ℝ × E => (p.1, s, p.2)) by fun_prop)

private theorem slice_patch (s : ℝ) {p : ℝ × E} (hp : p ∈ sliceDomain U V s) :
    ∃ (l r : ℝ) (hs : s ∈ Ioo l r) (W : Set E) (z : ℝ × E → E),
      p ∈ Ioo l r ×ˢ W ∧ IsOpen W ∧
      InitialFamily k U V (⟨s, Ioo_subset_Icc_self hs⟩ : Icc l r) W z ∧
      EqOn (sliceFlow U V s) z (Ioo l r ×ˢ W) ∧
      EqOn (sliceVelocity U V s) (fun x => V (x.1, z x)) (Ioo l r ×ˢ W) := by
  obtain ⟨l, r, hs, W, z, ht, hW, ha, hz⟩ := local_initial_family hU hv hk
    (s := s) (a := p.2) (t := p.1) hp
  have he : EqOn (sliceFlow U V s) z (Ioo l r ×ˢ W) := fun x hx =>
    (hz.solution x.2 hx.2).flow_eq hU hv hk (Ioo_subset_Icc_self hs)
      (hz.initial _ hx.2) (Ioo_subset_Icc_self hx.1)
  exact ⟨l, r, hs, W, z, ⟨ht, ha⟩, hW, hz, he, fun x hx =>
    congrArg (fun y => V (x.1, y)) (he hx)⟩

theorem spatial_sliceFlow (s : ℝ) : SpatialRegular k (sliceDomain U V s) (sliceFlow U V s) := by
  apply local_spatial
  intro p hp
  obtain ⟨l, r, hs, W, z, hm, ho, hz, he, _⟩ := slice_patch hU hv hk s hp
  exact ⟨_, z, isOpen_Ioo.prod ho, hm, he,
    spatial_restrict hz.spatial fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2⟩⟩

theorem spatial_sliceVelocity (s : ℝ) :
    SpatialRegular k (sliceDomain U V s) (sliceVelocity U V s) := by
  apply local_spatial
  intro p hp
  obtain ⟨l, r, hs, W, z, hm, ho, hz, _, he⟩ := slice_patch hU hv hk s hp
  exact ⟨_, _, isOpen_Ioo.prod ho, hm, he,
    spatial_restrict hz.velocity fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2⟩⟩

/-- The operator-valued derivative in time is the spatial jet of velocity,
a continuous field by `spatial_sliceVelocity`. -/
theorem time_jet_sliceFlow (s : ℝ) {p : ℝ × E} (hp : p ∈ sliceDomain U V s)
    (j : ℕ) (hj : (j : ℕ∞) ≤ k) :
    HasDerivAt (fun t => spatialJet j (sliceFlow U V s) (t, p.2))
      (spatialJet j (sliceVelocity U V s) p) p.1 := by
  obtain ⟨l, r, hs, W, z, hm, ho, hz, he, he'⟩ := slice_patch hU hv hk s hp
  rw [jet_eqOn (isOpen_Ioo.prod ho) he' j hm]
  have hd := hz.time_jet j hj p.1 (Ioo_subset_Icc_self hm.1) p.2 hm.2
  refine (hd.hasDerivAt (Icc_mem_nhds hm.1.1 hm.1.2)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hm.1] with t ht
  exact jet_eqOn (isOpen_Ioo.prod ho) he j (show (t, p.2) ∈ _ from ⟨ht, hm.2⟩)

theorem isOpen_stateDomain (t s : ℝ) : IsOpen (stateDomain U V t s) :=
  (isOpen_flowDomain hU hv hk).preimage
    (show Continuous (fun x : E => (t, s, x)) by fun_prop)

theorem contDiffOn_stateMap (t s : ℝ) :
    ContDiffOn ℝ k (stateMap U V t s) (stateDomain U V t s) := by
  refine (isOpen_stateDomain hU hv hk t s).contDiffOn_iff.mpr fun x hx => ?_
  obtain ⟨l, r, hs, W, z, hm, ho, hz, he, _⟩ := slice_patch hU hv hk s (p := (t, x)) hx
  obtain ⟨Z, hZ, heq⟩ := hz.paths
  let t₀ : Icc l r := ⟨t, Ioo_subset_Icc_self hm.1⟩
  let L : C(Icc l r, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ t₀
  refine ((L.contDiff.comp_contDiffOn hZ).contDiffAt (ho.mem_nhds hm.2)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hm.2] with y hy
  exact (he (show (t, y) ∈ _ from ⟨hm.1, hy⟩)).trans (heq y hy t₀).symm

/-- Both maps are of order `k` on their open domains and are two-sided
inverses there. -/
theorem state_diffeomorphism (t s : ℝ) :
    IsOpen (stateDomain U V t s) ∧ IsOpen (stateDomain U V s t) ∧
    ContDiffOn ℝ k (stateMap U V t s) (stateDomain U V t s) ∧
    ContDiffOn ℝ k (stateMap U V s t) (stateDomain U V s t) ∧
    MapsTo (stateMap U V t s) (stateDomain U V t s) (stateDomain U V s t) ∧
    MapsTo (stateMap U V s t) (stateDomain U V s t) (stateDomain U V t s) ∧
    InvOn (stateMap U V s t) (stateMap U V t s) (stateDomain U V t s) (stateDomain U V s t) := by
  have inv (t s : ℝ) (x : E) (hx : x ∈ stateDomain U V t s) :
      stateMap U V t s x ∈ stateDomain U V s t ∧ stateMap U V s t (stateMap U V t s x) = x := by
    obtain ⟨he, hrev⟩ := flow_reverse hU hv hk (s := s) (t := t) (a := x) hx
    refine ⟨?_, hrev⟩
    change s ∈ flowTime U V t (flow U V (t, s, x))
    rw [he]
    exact (flow_initial hU hv hk (initial_mem (t := t) (s := s) (a := x) hx)).1
  exact ⟨isOpen_stateDomain hU hv hk t s, isOpen_stateDomain hU hv hk s t,
    contDiffOn_stateMap hU hv hk t s, contDiffOn_stateMap hU hv hk s t,
    fun x hx => (inv t s x hx).1, fun x hx => (inv s t x hx).1,
    fun x hx => (inv t s x hx).2, fun x hx => (inv s t x hx).2⟩

end Curvature.Optical
