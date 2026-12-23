import Curvature.ProductSlab.ShortWave.Energy
import Curvature.Recovery.AtomData.Norms

/-!
# The faces of the phases in the wave product

For Lemma `st:fd179-1:atoms` and the last sentence of Definition `st:fd179-1:prefix`. The level
`u_σ(·,ω) = h` is the level `-σu_σ(·,ω) = -σh` of the wave product, with the same measure
`n dt dA_t`, the same future generator and the same screen. An empty level has measure zero. Hence
the face norms of a scalar over a closed cut are at most the supremum over the faces of the wave
product, and its energy is at most the energy of its pullback.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.AtomData

open Angular (Space Sphere)
open Connection (Setting)
open DivCurl (arrayNorm arrayNorm_reindex)
open Harmonic (X)
open Optical.NormalizedPhase.Interval
open ProductSlab (Face Window)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ}

section Place

variable (P : FramedProduct C 0 S Λ) (W : Window S)

/-- The coordinates `(t,x)` of a window embed its part of the wave product into the slab. -/
theorem place_embedding : Topology.IsEmbedding (place P W) := by
  refine P.chart.embedding.of_comp_iff.mp ?_
  have he : P.chart.map ∘ place P W = Prod.map Subtype.val id :=
    funext fun q => P.map_point (W.sub q.1.property) q.2
  rw [he]
  exact Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id

/-- The points over the times of a window have coordinates in the window. -/
theorem place_onto {p : M} (hp : t p ∈ Icc W.a W.b) : p ∈ range (place P W) := by
  refine ⟨(⟨t p,hp⟩,(P.chart.map p).2),?_⟩
  have h : ((t p,(P.chart.map p).2) : ℝ × X) = P.chart.map p := Prod.ext (P.chart.clock p).symm rfl
  exact (congrArg P.point h).trans (P.point_map p)

end Place

section Levels

variable {P : FramedProduct C 0 S Λ} {D : ProductSlab.Data S} (hD : SameProduct D.toFramed P)
  {Φ : FaceFamily I g t} (hu : ∀ σ θ q, D.u σ θ q = Φ.u σ (place P D.full q,θ))

include hu in
/-- The function `-σu_σ(·,ω)` of the wave product is the one of the faces. -/
theorem oriented_map (σ : Sign) (θ : Sphere) : D.w D.full σ θ =
    Coarea.oriented σ.val (fun p => Φ.u σ (p,θ)) ∘ place P D.full :=
  funext fun q => congrArg (-σ.val * ·) (hu σ θ q)

variable [MeasurableSpace M] [BorelSpace M]
include hD hu

/-- The measure `n dt dA_t` of the level `u_σ(·,ω) = h` is the one of the level `-σu_σ(·,ω) = -σh`
of the wave product. -/
theorem level_measure (σ : Sign) (θ : Sphere) (a : ℝ) :
    (((D.null D.full σ θ).nuL (-σ.val * a)).map Subtype.val).map (place P D.full) =
      (Φ.signed (P.slab.temporal P.long) C.clock σ θ).face a := by
  haveI := P.secondCountable
  refine ((hD.window D.full).level_map (Φ.signed (P.slab.temporal P.long) C.clock σ θ).null
    (D.null D.full σ θ) (oriented_map hu σ θ) (place_embedding P D.full) (fun _ h => h)
      (fun p hp => place_onto P D.full hp) (-σ.val * a)).trans ?_
  exact Measure.restrict_eq_self_of_ae_mem (.of_forall fun p => P.slab.values P.long p)

/-- **Definition** `st:fd179-1:prefix`, the labels of the levels. The level `u_σ(·,ω) = h` of the
faces is the level `-σu_σ(·,ω) = c` of the wave product with the label `c = -σh`. Both levels have
the same points, the same measure `n dt dA_t`, the same future generator and the same gradient along
the screens. -/
theorem same_level (σ : Sign) (θ : Sphere) (a : ℝ) :
    place P D.full ⁻¹' {p | Φ.u σ (p,θ) = a} = {q | D.w D.full σ θ q = -σ.val * a} ∧
    (((D.null D.full σ θ).nuL (-σ.val * a)).map Subtype.val).map (place P D.full) =
      (Φ.signed (P.slab.temporal P.long) C.clock σ θ).face a ∧
    (∀ q, mfderiv A I (place P D.full) q ((D.null D.full σ θ).L q) =
      Φ.generator σ θ (place P D.full q)) ∧
    ∀ f : M → ℝ, SmoothScalar I f → ∀ q, mfderiv A I (place P D.full) q
      ((D.null D.full σ θ).angular (f ∘ place P D.full) q) =
        Φ.sectionGradient σ θ f (place P D.full q) := by
  have hs := Φ.signed (P.slab.temporal P.long) C.clock σ θ
  refine ⟨?_,level_measure hD hu σ θ a,fun q => ?_,fun f hf q => ?_⟩
  · rw [hs.level a,oriented_map hu σ θ]
    rfl
  · refine ((hD.window D.full).generator_map hs.null (D.null D.full σ θ) (oriented_map hu σ θ)
      q).trans ?_
    exact (Φ.fields (P.slab.temporal P.long) C.clock σ θ _).2
  · refine ((hD.window D.full).screen_map hs.null (D.null D.full σ θ) (oriented_map hu σ θ) hf
      q).trans ?_
    exact (Φ.sectionGradient_eq (P.slab.temporal P.long) C.clock σ θ f _).symm

/-! ### Face norms and energies of a scalar -/

omit [MeasurableSpace M] [BorelSpace M] in
/-- The two lengths of the face derivatives of `df` agree. -/
theorem face_lengths (σ : Sign) (θ : Sphere) {f : M → ℝ} (hf : SmoothScalar I f)
    (q : D.full.J × Space) :
    Φ.sectionLength σ θ (grad C (single f)) (place P D.full q) = √(∑ i, (D.null D.full σ θ
      ).angularLength (fun z => (D.setting D.full).d (f ∘ place P D.full) z i) q ^ 2) ∧
    arrayNorm (Φ.alongGenerator σ θ (grad C (single f)) (place P D.full q)) =
      √(∑ i, mvfderiv A (fun z => (D.setting D.full).d (f ∘ place P D.full) z i) q
        ((D.null D.full σ θ).L q) ^ 2) := by
  have hs := Φ.signed (P.slab.temporal P.long) C.clock σ θ
  have hd (i : Fin 3) : (fun z => (D.setting D.full).d (f ∘ place P D.full) z i) =
      (fun p => C.d f p i) ∘ place P D.full :=
    funext fun z => congrFun ((hD.window D.full).d_map hf z) i
  constructor
  · refine (arrayNorm_reindex (Equiv.prodUnique (Fin 3) Unit) fun i =>
      √(g _ (Φ.sectionGradient σ θ (fun z => C.d f z i) (place P D.full q))
        (Φ.sectionGradient σ θ (fun z => C.d f z i) (place P D.full q)))).trans ?_
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_)
    rw [hd,(hD.window D.full).angular_map hs.null (D.null D.full σ θ) (oriented_map hu σ θ)
      (ProductSlab.smooth_d C hf i)]
    exact congrArg (fun v => √(g (place P D.full q) v v))
      (Φ.sectionGradient_eq (P.slab.temporal P.long) C.clock σ θ (fun z => C.d f z i) _)
  · refine (arrayNorm_reindex (Equiv.prodUnique (Fin 3) Unit) fun i =>
      mvfderiv I (fun z => C.d f z i) (place P D.full q)
        (Φ.generator σ θ (place P D.full q))).trans ?_
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_)
    rw [hd,(hD.window D.full).ray_map hs.null (D.null D.full σ θ) (oriented_map hu σ θ)
      (ProductSlab.smooth_d C hf i)]
    exact congrArg _ (Φ.fields (P.slab.temporal P.long) C.clock σ θ _).2.symm

variable (K : ClosedCut P.J) (hK : K.left < K.right)

/-- The face norms of a scalar over a closed cut are at most the supremum over the faces of the
wave product. An empty level has measure zero. -/
theorem flux_le (x : Sign × Sphere × ℝ) {f : M → ℝ} (hf : SmoothScalar I f) :
    P.slab.entryFlux P.long Φ K x f ≤
      ⨆ F : Face D D.full, F.windowNorm (windowOf K hK) (f ∘ place P D.full) := by
  haveI := P.secondCountable
  have hc : Measurable t := C.clock.mdifferentiable.continuous.measurable
  have hr : range (place P D.full) = univ :=
    eq_univ_of_forall fun p => place_onto P D.full (P.slab.values P.long p)
  have e : MeasurableEmbedding (place P D.full) :=
    (place_embedding P D.full).measurableEmbedding (hr ▸ .univ)
  let ν := ((D.null D.full x.1 x.2.1).nuL (-x.1.val * x.2.2)).map Subtype.val
  have hm : P.slab.faceMeasure P.long Φ K x =
      (ν.restrict {q | q.1.val ∈ Icc K.left K.right}).map (place P D.full) := by
    rw [FramedSlab.faceMeasure,← level_measure hD hu x.1 x.2.1 x.2.2,e.restrict_map]
    refine congrArg (fun s => (ν.restrict s).map (place P D.full)) (Set.ext fun q => ?_)
    rw [mem_preimage,mem_preimage,place_clock P D.full q]
    rfl
  by_cases hx : ∃ q : D.full.J × Space, D.w D.full x.1 x.2.1 q = -x.1.val * x.2.2
  · let F : Face D D.full := ⟨x.1,x.2.1,-x.1.val * x.2.2,0,S,D.pos,Subset.rfl,
      hx.imp fun q hq => ⟨hq,q.1.2⟩⟩
    refine le_trans (le_of_eq ?_) (le_iSup (fun F : Face D D.full =>
      F.windowNorm (windowOf K hK) (f ∘ place P D.full)) F)
    have hF : F.measure = ν := Measure.restrict_eq_self_of_ae_mem (.of_forall fun q => q.1.2)
    have hl := face_lengths hD hu x.1 x.2.1 hf
    rw [FramedSlab.entryFlux,FramedSlab.faceFlux,hm,e.eLpNorm_map_measure,e.eLpNorm_map_measure,
      Face.windowNorm,hF]
    exact congrArg₂ (· + ·) (congrArg (eLpNorm · 2 _) (funext fun q => (hl q).1))
      (congrArg (eLpNorm · 2 _) (funext fun q => (hl q).2))
  · have hν : ν = 0 := by
      haveI : IsEmpty (Coarea.Sheet (D.w D.full x.1 x.2.1) (-x.1.val * x.2.2)) :=
        ⟨fun q => hx ⟨q.val,q.property⟩⟩
      exact (congrArg _ (Measure.eq_zero_of_isEmpty _)).trans (Measure.map_zero _)
    rw [FramedSlab.entryFlux,FramedSlab.faceFlux,hm,hν,Measure.restrict_zero,Measure.map_zero,
      eLpNorm_measure_zero,eLpNorm_measure_zero,add_zero]
    exact zero_le

/-- The energy of a scalar over a closed cut is at most the energy `𝓔(φ;I)` of its pullback. -/
theorem energy_le {f : M → ℝ} (hf : SmoothScalar I f) : P.slab.entryEnergy P.long Φ K f ≤
    D.entryEnergy (windowOf K hK) (f ∘ place P D.full) := by
  refine add_le_add (iSup_le fun s => ?_) (iSup₂_le fun x _ => flux_le hD hu K hK x hf)
  let W : Window S := windowOf K hK
  have h₁ : D.over W (f ∘ place P D.full) = f ∘ place P W := rfl
  refine le_trans (le_of_eq ?_) (le_iSup (fun r : W.J =>
    D.norm W 2 (ProductSlab.secondLen (D.setting W) (D.over W (f ∘ place P D.full))) r +
      D.norm W 2 (ProductSlab.mixedLen (D.setting W) (D.over W (f ∘ place P D.full))) r)
        ⟨s.val,s.property⟩)
  rw [h₁,(hD.window W).secondLen_map hf,(hD.window W).mixedLen_map hf,slice_norm hD,slice_norm hD]
  rfl

end Levels

end Curvature.Recovery.AtomData
