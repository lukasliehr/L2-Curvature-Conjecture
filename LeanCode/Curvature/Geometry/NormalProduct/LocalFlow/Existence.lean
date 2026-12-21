import Curvature.Geometry.NormalProduct.LocalFlow.Lift

/-!
# Uniform local solutions of the normal equation

Restrict the smooth Euclidean evaluation map of
`st:optical:maximal-flow` to a product of two copies of one real
interval and a spatial ball. The domain of the extended velocity
lies in the open clock chart. Intersecting the final time with J
therefore gives an orbit through the entire allowed time window.
-/

open Filter Module Set Manifold IsManifold Metric
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)
open Optical

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {J : Time.Domain}
    {g : BilinearField I M} [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] (h : Space I g J t) (ht : SmoothScalar I t)
include h ht

theorem localFlow (p : M) : Nonempty (LocalFlow I g J t p) := by
  obtain ⟨c⟩ := h.clockChart ht p
  obtain ⟨U,V,ho,hm,hw,hv,he⟩ := c.velocity_extension h.slab.metric.toSmoothMetric ht h.slab.timelike
  have H := spatialRegular_of_smooth ho hv
  have h₀ : (t p,(c.e p).2) ∈ U := by rw [← c.time _ c.mem,Prod.mk.eta]; exact hm
  have hd : (t p,t p,(c.e p).2) ∈ flowDomain U V := (flow_initial ho H le_top h₀).1
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp (isOpen_flowDomain ho H le_top) _ hd
  let W := ball (t p) r
  let B := ball (c.e p).2 r
  have hbox : W ×ˢ W ×ˢ B ⊆ flowDomain U V := by
    rintro ⟨u,s,x⟩ ⟨hu,hs,hx⟩
    exact hB (by
      rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
      exact max_lt hu (max_lt hs hx))
  have hs (s) (hs : s ∈ W) (x) (hx : x ∈ B) : (s,x) ∈ U :=
    initial_mem (t := s) (hbox (show (s,s,x) ∈ W ×ˢ W ×ˢ B from ⟨hs,hs,hx⟩))
  have hs' (s) (hs : s ∈ W) (x) (hx : x ∈ B) : W ⊆ flowTime U V s x :=
    fun u hu => hbox (show (u,s,x) ∈ W ×ˢ W ×ˢ B from ⟨hu,hs,hx⟩)
  have hc := (smooth_flow ho hv).mono hbox
  refine ⟨⟨c,W,B,isOpen_ball,isOpen_ball,mem_ball_self hr,mem_ball_self hr,
    (convex_ball _ _).ordConnected,flow U V,hc,?_,?_,?_⟩⟩
  · intro s hs₀ x hx
    exact (flow_initial ho H le_top (hs s hs₀ x hx)).2
  · intro u hu s hs₀ x hx
    rw [c.target]
    exact ⟨hw ((flow_solution ho H le_top (hs s hs₀ x hx)).graph u (hs' s hs₀ x hx hu.1)),
      hu.2,mem_univ _⟩
  · intro s hs₀ x hx
    have Hs := flow_solution ho H le_top (hs s hs₀ x hx)
    apply c.lift (z := trajectory U V s x) he hw inter_subset_right
    · rw [inter_comm]
      exact J.uniqueDiff.inter isOpen_ball
    · exact hc.comp (f := fun u => (u,s,x)) (contDiffOn_id.prodMk contDiffOn_const)
        (fun _ hu => ⟨hu.1,hs₀,hx⟩)
    · exact fun _ hu => Hs.graph _ (hs' s hs₀ x hx hu.1)
    · exact fun _ hu => (Hs.hasDerivWithinAt _ (hs' s hs₀ x hx hu.1)).mono
        (inter_subset_left.trans (hs' s hs₀ x hx))

theorem local_orbit (p : M) :
    ∃ W : Set ℝ, IsOpen W ∧ W.OrdConnected ∧ t p ∈ W ∧
      ∀ᶠ q in 𝓝 p, t q ∈ W ∩ J.carrier ∧
        ∃ γ, Orbit I g t (W ∩ J.carrier) γ ∧ γ (t q) = q := by
  obtain ⟨L⟩ := h.localFlow ht p
  exact ⟨L.W,L.open_W,L.connected_W,L.mem_W,(L.open_near.eventually_mem L.mem_near).mono
    fun q hq => ⟨L.mem_interval hq,L.curve q,L.orbit hq,L.initial hq⟩⟩

end Curvature.Temporal.Space
