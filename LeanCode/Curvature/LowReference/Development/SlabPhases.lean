import Curvature.LowReference.Development.Agreement
import Curvature.Strategy.Selected.LabelMap
import Curvature.Strategy.Selected.Phases

/-!
# The phases of a selected product on its spacetime

For definition `st:fd180-6:datum` and `st:a30-framed-reference:windows`. The product map F of a slab
is an étale embedding up to both caps. A family on `M × S²` whose pullback by `F × id` is jointly
smooth is therefore jointly smooth. A pair of signed phases on the framed product of a development
is the pullback of one pair of signed phases on the spacetime.
-/

open Filter Module Set IsManifold Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Space Sphere)
open Bel (ChartPoint)
open Harmonic (X)
open Optical.Lapse.Labels (chart_open ident ident_mem rate_push slope_push)
open Optical.NormalData (Family Model Sign)
open Restart.GraphSlab (interval)
open Strategy (Phases Slab)
open Strategy.NormalGraph (SpaceData)
open Strategy.Provisional (PhasePair)
open Temporal (Leaf)
open Terminal (ChartComparison FramedDevelopment)

section Labels

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {F : ℝ × X → M} {s : ℝ}
    {h₀ : 0 < s} (P : NormalLapse.Product (V := X) I g (Time.Domain.closedInterval h₀) t F)

omit [IsManifold I ∞ M] in
include P in
/-- A family on the slab times the sphere is jointly smooth if its pullback is. -/
theorem pair_of_labels {u : Family} (hu : Optical.Slab.SmoothParam Model (Icc 0 s) u)
    {ψ : M × Sphere → ℝ} (h : ∀ z ∈ Optical.Lapse.slab s, ∀ θ, ψ (F z,θ) = u (z.1,z.2,θ)) :
    SmoothScalar (I.prod (𝓡 2)) ψ := by
  rintro ⟨p,θ⟩ ⟨a,θ₀⟩ hp
  rw [extChartAt_prod] at hp
  obtain ⟨hp,hθ⟩ : p ∈ (extChartAt I a).source ∧ θ ∈ (extChartAt (𝓡 2) θ₀).source := hp
  obtain ⟨⟨r,x⟩,rfl⟩ := P.onto p
  obtain ⟨R,hR⟩ := P.chart ident ident_mem r r.property x (mem_univ x) a hp
  replace hR : ((r:ℝ),x) ∈ R.D := hR
  let χ := chartAt Model (x,θ₀)
  have hχ : (x,θ) ∈ χ.source := ⟨mem_univ _,by rwa [extChartAt_source] at hθ⟩
  obtain ⟨U,G,hU,hzU,hG,he⟩ := Optical.Slab.germ_iff.mp
    (hu χ (chart_mem_maximalAtlas _) r r.property (x,θ) hχ)
  have hi := R.invertible ((r:ℝ),x) ⟨⟨r.property,mem_univ x⟩,hR⟩
  have hdim : finrank ℝ (ℝ × X) = finrank ℝ E := by
    rw [P.dimension,finrank_prod,finrank_self,P.spatial]
  let L := LinearEquiv.ofBijective (fderiv ℝ R.f ((r:ℝ),x)).toLinearMap hi.bijective
  obtain ⟨e,hf,hze,hs,-,hinv⟩ := smoothLocalInverse_of_linearEquiv R.isOpen hR R.smooth
    (by simp) (L := L) rfl
  have hq : IsOpen {q : Time.Domain.closedInterval h₀ × X | ((q.1:ℝ),q.2) ∈ e.source} :=
    e.open_source.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let O : Set M := (fun q : Time.Domain.closedInterval h₀ × X => F (q.1,q.2)) ''
    {q | ((q.1:ℝ),q.2) ∈ e.source}
  have hO : IsOpen O := (P.embedding.toHomeomorphOfSurjective P.onto).isOpenMap _ hq
  obtain ⟨W,hW,hWO⟩ := chart_open (I := I) hO a
  have hv : e ((r:ℝ),x) = extChartAt I a (F (r,x)) :=
    (congrFun hf _).trans (R.agrees r r.property x (mem_univ x) hR)
  let b : E × Angular.ChartPlane → ℝ × Model := fun q => ((e.symm q.1).1,(e.symm q.1).2,q.2)
  have hb : ContDiffOn ℝ ∞ b ((e.target ∩ W) ×ˢ univ) := by
    have h₁ : ContDiffOn ℝ ∞ (fun q : E × Angular.ChartPlane => e.symm q.1)
        ((e.target ∩ W) ×ˢ univ) := hinv.comp contDiffOn_fst fun q hq => hq.1.1
    exact h₁.fst.prodMk (h₁.snd.prodMk contDiffOn_snd)
  have hx : extChartAt (I.prod (𝓡 2)) (a,θ₀) = (extChartAt I a).prod (extChartAt (𝓡 2) θ₀) :=
    extChartAt_prod _
  refine ⟨G ∘ b,((e.target ∩ W) ×ˢ univ) ∩ b ⁻¹' U,
    hb.continuousOn.isOpen_inter_preimage ((e.open_target.inter hW).prod isOpen_univ) hU,?_,
    hG.comp (hb.mono inter_subset_left) fun _ hz => hz.2,?_⟩ <;> rw [hx]
  · refine ⟨⟨⟨?_,(hWO _ hp).mpr ⟨(r,x),hze,rfl⟩⟩,mem_univ _⟩,?_⟩
    · change extChartAt I a (F (r,x)) ∈ e.target
      rw [← hv]
      exact e.map_source hze
    · change ((e.symm (extChartAt I a (F (r,x)))).1,(e.symm (extChartAt I a (F (r,x)))).2,
        extChartAt (𝓡 2) θ₀ θ) ∈ U
      rw [← hv,e.left_inv hze]
      exact hzU
  · rintro ⟨p',θ'⟩ ⟨hp',hθ'⟩ ⟨⟨⟨-,hp''⟩,-⟩,hU'⟩
    obtain ⟨⟨r',x'⟩,hq',rfl⟩ := (hWO _ hp').mp hp''
    have hq'' : ((r':ℝ),x') ∈ e.source := hq'
    have hv' : e ((r':ℝ),x') = extChartAt I a (F (r',x')) :=
      (congrFun hf _).trans (R.agrees r' r'.property x' (mem_univ x') (hs hq''))
    have h₁ : b (extChartAt I a (F (r',x')),extChartAt (𝓡 2) θ₀ θ') =
        ((r':ℝ),x',extChartAt (𝓡 2) θ₀ θ') := by
      change ((e.symm (extChartAt I a (F (r',x')))).1,(e.symm (extChartAt I a (F (r',x')))).2,_) = _
      rw [← hv',e.left_inv hq'']
    have h₂ : ((r':ℝ),x',extChartAt (𝓡 2) θ₀ θ') ∈ U := h₁ ▸ hU'
    have h₃ : (extChartAt (𝓡 2) θ₀).symm (extChartAt (𝓡 2) θ₀ θ') = θ' :=
      (extChartAt (𝓡 2) θ₀).left_inv hθ'
    have h₄ : ((r':ℝ),x',extChartAt (𝓡 2) θ₀ θ') ∈ Optical.Slab.side (Icc 0 s) Model :=
      ⟨r'.property,mem_univ _⟩
    refine (congrArg G h₁).trans ((he ⟨h₄,h₂⟩).trans ?_)
    change u ((r':ℝ),x',(extChartAt (𝓡 2) θ₀).symm (extChartAt (𝓡 2) θ₀ θ')) = _
    rw [h₃]
    exact (h ((r':ℝ),x') ⟨r'.property,mem_univ _⟩ θ').symm

end Labels

section Product

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    {a : ℝ} {ha : 0 < a} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval ha, ChartedSpace X (Leaf (interval ha).toDomain t s)]
    [∀ s : interval ha, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha).toDomain t s)]
    {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    {d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F} (P : FramedDevelopment ha d)
    (Q : PhasePair P.product)

/-- The labels `(t,P)(q)` of a point of the spacetime. -/
def pointLabels (d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F) (q : M) : ChartPoint :=
  (t q,d.product.label q)

theorem pointLabels_mem (q : M) : pointLabels d q ∈ Optical.Lapse.slab a :=
  ⟨d.space.slab.values q,mem_univ _⟩

theorem pointLabels_point (q : M) : F (pointLabels d q) = q :=
  Terminal.FrameCover.point_labels d q

theorem pointLabels_map {z : ChartPoint} (hz : z ∈ Optical.Lapse.slab a) :
    pointLabels d (F z) = z := Terminal.FrameCover.labels_point d hz

/-- The pair `u_σ(q,ω) = u_σ(t(q),P(q),ω)` on the spacetime is jointly smooth. -/
theorem slab_pair (σ : Sign) : SmoothScalar ((𝓡∂ 4).prod (𝓡 2)) fun q : M × Sphere =>
    Q.u σ ((pointLabels d q.1).1,(pointLabels d q.1).2,q.2) :=
  pair_of_labels (Coulomb.TimeRecord.framed_labels P) (Q.smooth σ) fun _ hz θ =>
    congrArg (fun y : ChartPoint => Q.u σ (y.1,y.2,θ)) (pointLabels_map hz)

theorem slab_angle (σ : Sign) (θ : Sphere) : SmoothScalar (𝓡∂ 4) fun q : M =>
    Q.u σ ((pointLabels d q).1,(pointLabels d q).2,θ) := by
  intro p b hp
  obtain ⟨G,D,R⟩ := Dispersive.exists_rep (slab_pair P Q σ) hp θ
  exact ⟨_,_,R.at_angle (mem_extChartAt_source θ) R.mem⟩

/-- The rate and the slope of the pair on the spacetime are those on the product. -/
theorem slab_derivatives (σ : Sign) (θ : Sphere) (q : M) :
    mvfderiv A₄ (fun q => Q.u σ ((pointLabels d q).1,(pointLabels d q).2,θ)) q
        (normal A₄ g t q) =
      P.product.product.rate (pointLabels d q) (fun z => Q.u σ (z.1,z.2,θ)) ∧
    Coarea.slope A₄ g t (fun q => Q.u σ ((pointLabels d q).1,(pointLabels d q).2,θ)) q =
      P.product.product.length (pointLabels d q)
        (P.product.product.grad (pointLabels d q) fun z => Q.u σ (z.1,z.2,θ)) := by
  have hz := pointLabels_mem (d := d) q
  have he (z : ChartPoint) (h : z ∈ Optical.Lapse.slab a) :
      Q.u σ ((pointLabels d (F z)).1,(pointLabels d (F z)).2,θ) = Q.u σ (z.1,z.2,θ) :=
    congrArg (fun y : ChartPoint => Q.u σ (y.1,y.2,θ)) (pointLabels_map h)
  have h₁ := rate_push (Coulomb.TimeRecord.framed_labels P) P.slab.setting (slab_angle P Q σ θ) hz
  have h₂ := slope_push (Coulomb.TimeRecord.framed_labels P) P.slab.setting (slab_angle P Q σ θ) hz
  rw [pointLabels_point (d := d) q] at h₁ h₂
  refine ⟨h₁.symm.trans ?_,h₂.symm.trans ?_⟩
  · exact congrArg (fun y : ℝ => (P.product.n (pointLabels d q))⁻¹ * y)
      (derivWithin_congr (fun r hr => he (r,_) ⟨hr,mem_univ _⟩) (he _ hz))
  · have h₃ : (fun x : X => Q.u σ ((pointLabels d (F ((pointLabels d q).1,x))).1,
        (pointLabels d (F ((pointLabels d q).1,x))).2,θ)) =
        fun x => Q.u σ ((pointLabels d q).1,x,θ) :=
      funext fun x => he (_,x) ⟨hz.1,mem_univ _⟩
    exact congrArg (fun f : X → ℝ => P.product.product.length (pointLabels d q)
      (gradient 𝓘(ℝ,Space) (P.product.product.h (pointLabels d q).1) f (pointLabels d q).2)) h₃

/-- The signed phases of the framed product on the spacetime. -/
def slabPhases : Phases P.slab where
  u σ q := Q.u σ ((pointLabels d q.1).1,(pointLabels d q.1).2,q.2)
  smooth := slab_pair P Q
  positive σ θ q := by
    refine lt_of_lt_of_eq ?_ (slab_derivatives P Q σ θ q).2.symm
    exact Q.slope_pos σ θ (pointLabels_mem (d := d) q)
  equation σ θ q := (slab_derivatives P Q σ θ q).1.trans
    ((Q.equation σ _ (pointLabels_mem (d := d) q).1 θ).trans
      (congrArg (-σ.val * ·) (slab_derivatives P Q σ θ q).2.symm))

/-- In the labels the phases on the spacetime are the pair of the product. -/
theorem slabPhases_labels (σ : Sign) {z : ChartPoint} (hz : z ∈ Optical.Lapse.slab a)
    (θ : Sphere) : (slabPhases P Q).u σ (F z,θ) = Q.u σ (z.1,z.2,θ) :=
  congrArg (fun y : ChartPoint => Q.u σ (y.1,y.2,θ)) (pointLabels_map hz)

end Product

end Curvature.LowReference.Selected
