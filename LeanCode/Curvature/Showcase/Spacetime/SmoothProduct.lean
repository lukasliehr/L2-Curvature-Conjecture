import Curvature.Geometry.NormalProduct

/-!
# A normal parametrization of a spacetime with a smooth clock is a smooth product

The parametrization `F` is given, so its lines `s ↦ F(s,x)` are orbits of the normal velocity over
the whole time interval. For a smooth clock the smooth dependence of these orbits on the initial
point gives open smooth representatives of `F` and of its inverse, also at the included ends. The
Cauchy property is not used, in contrast to the construction of the product from the trajectories.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    (P : Parametrization I g J t F)

/-- The line of the parametrization through a given point. -/
def line (p : M) (s : ℝ) : M := F (s,P.label p)

theorem line_start (p : M) : P.line p (t p) = p := by
  have h : P.homeo (P.homeo.symm p) = p := P.homeo.apply_symm_apply p
  change F ((P.homeo.symm p).1.val,(P.homeo.symm p).2) = p at h
  rwa [P.fst_inverse] at h

theorem label_point {s : ℝ} (hs : s ∈ J.carrier) (x : N) : P.label (F (s,x)) = x :=
  P.label_map ⟨s,hs⟩ x

theorem line_map (s : J) (x : N) (r : ℝ) : P.line (F (s.val,x)) r = F (r,x) :=
  congrArg (fun y => F (r,y)) (P.label_map s x)

variable [IsManifold I ∞ M] [IsManifold S ∞ N]

theorem line_orbit (p : M) : Orbit I g t J.carrier (P.line p) :=
  P.orbit (P.label p)

variable [FiniteDimensional ℝ E] [T2Space M] [∀ s : J, ChartedSpace X (Leaf J t s)]
    (h : Space I g J t) (ht : SmoothScalar I t)
include P h ht

theorem line_joint (p : M) {s : ℝ} (hs : s ∈ J.carrier) : JointAt I J P.line p s :=
  h.orbit_joint ht P.line_orbit P.line_start p hs

variable [∀ s : J, IsManifold S ∞ (Leaf J t s)]

/-- The inverse label map has open smooth representatives, also at the included ends. -/
theorem label_representatives : SmoothInverse I t P.label := by
  obtain ⟨r₀,hr₀,_⟩ := J.proper
  let r : J := ⟨r₀,hr₀⟩
  let d := P.diffeo h r
  have hd (p : M) : d.symm (P.map r (P.label p)) = P.label p :=
    (P.diffeo_symm_apply h r _).trans (P.label_map r _)
  intro χ hχ p hp a ha
  let O := d.symm ⁻¹' χ.source
  have ho : IsOpen O := χ.open_source.preimage d.symm.continuous
  have hc : ContMDiffOn S S ∞ (χ ∘ d.symm) O :=
    (contMDiffOn_of_mem_maximalAtlas hχ).comp d.symm.contMDiff.contMDiffOn (mapsTo_preimage _ _)
  have hO : P.map r (P.label p) ∈ O := by
    change d.symm (P.map r (P.label p)) ∈ χ.source
    rwa [hd]
  obtain ⟨A,U,hU,hm,hA,he⟩ := h.leaf_readout (Y := fun q => P.map r (P.label q))
    (JointAt.extensions r.property fun q => P.line_joint h ht q r.property) ho hc ha hO
  obtain ⟨τ,V,B⟩ := ht p a ha
  refine ⟨fun x => (τ x,A x),V ∩ U,B.isOpen.inter hU,⟨B.mem,hm⟩,
    (B.smooth.mono inter_subset_left).prodMk (hA.mono inter_subset_right),?_⟩
  intro q hq hu
  obtain ⟨hx,hy⟩ := he q hq hu.2
  have hx' : d.symm (P.map r (P.label q)) ∈ χ.source := hx
  rw [Function.comp_apply,hd] at hy
  rw [hd] at hx'
  exact ⟨hx',Prod.ext (B.agrees _ hq hu.1) hy⟩

/-- The parametrization has open smooth representatives in every pair of charts. -/
theorem forward_representatives {χ : OpenPartialHomeomorph N X} (hχ : χ ∈ maximalAtlas S ∞ N)
    {s : ℝ} (hs : s ∈ J.carrier) {x : N} (hx : x ∈ χ.source) {a : M}
    (ha : F (s,x) ∈ (extChartAt I a).source) :
    ∃ R : NormalLapse.Rep I J F χ a, (s,χ x) ∈ R.D := by
  obtain ⟨r₀,hr₀,_⟩ := J.proper
  let r : J := ⟨r₀,hr₀⟩
  have hdim : finrank ℝ (ℝ × X) = finrank ℝ E := by
    rw [finrank_prod,finrank_self,h.slab.spatial,h.slab.dimension]
  have hl (v : ℝ) (y : N) : P.line (ambient F r.val y) v = F (v,y) := P.line_map r y v
  obtain ⟨R,hR⟩ := (P.line_joint h ht (ambient F r.val x) hs).product
    (P.smooth r.val r.property) hχ hx (by rwa [hl])
  have h₀ : P.label (F (s,x)) ∈ χ.source := by rwa [P.label_point hs x]
  obtain ⟨G,U,ho,hm,hG,he⟩ := P.label_representatives h ht χ hχ _ h₀ a ha
  obtain ⟨Q,hQ,_⟩ := NormalLapse.Rep.of_inverse (X := F) hdim R.isOpen ho R.smooth
    (hG.of_le (by simp))
    (fun v hv y hy hz => by simpa only [hl] using R.maps v hv y hy hz)
    (fun v hv y hy hz => by simpa only [hl] using R.agrees v hv y hy hz)
    (fun v hv y _ hp hu => by
      rw [(he _ hp hu).2,P.label_point hv y,P.level v hv y]) hs hx hR hm
  exact ⟨Q,hQ⟩

/-- For a smooth clock the parametrization is a smooth normal product with a smooth inverse. -/
theorem smooth_of_clock :
    NormalLapse.Product (V := X) I g J t F ∧ SmoothInverse I t P.label :=
  ⟨⟨h.slab.dimension,h.slab.spatial,h.slab.metric,h.atlas,ht,h.slab.timelike,P.embedding,P.onto,
    P.level,fun _ hχ _ hs _ hx _ ha => P.forward_representatives h ht hχ hs hx ha,P.velocity⟩,
    P.label_representatives h ht⟩

end Curvature.Temporal.Parametrization
