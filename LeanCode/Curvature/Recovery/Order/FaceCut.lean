import Curvature.Atoms.Setting.FaceCut
import Curvature.Atoms.Sheet.CutMeasure
import Curvature.Atoms.Sheet.Gradient
import Curvature.Recovery.Order.Slab

/-!
# The faces of a low slab as null hypersurfaces

Definition `st:universal-order:setting` (2). Over a cut of positive length the level
`u_σ(·,ω) = h` of a reference slab is an embedded null hypersurface with boundary in the two caps.
Its tangent space is the orthogonal complement of the generator `ℓ = T + σ ∇u/|∇u|`, its surface
measure is `n dt dA_t` and the section gradient is `∇_P`. The time cut has charts in a half space,
so the null face is constructed in the cut and mapped to the slab, whose charts are arbitrary.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Angular (Sphere)
open Atoms (NullFace Section)
open Bel.Boundary
open Connection (Setting)
open Harmonic (X)
open Strategy (Sign)
open Temporal (Leaf inclusion)
open TimeCut (Cut restricted)

universe w

variable {E H : Type*} {M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-! ### Null faces of a time cut -/

section Cut

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] {a b : ℝ}
  {K : Time.Domain} (D : TimeCut.Structure I t K) {j : N → Cut t K}

local notation "ι" => (Subtype.val : Cut t K → M)

omit [IsManifold I ∞ M] in
/-- A null face of a time cut is a null face of the slab, for slabs with any model. -/
theorem nullFace_of_cut (hd : finrank ℝ E = 4) (hg : IsLorentzian I g) (ht : SmoothScalar I t)
    (htime : ∀ q, clockSquare I g t q < 0) :
    letI := D.charts
    NullFace (𝓡∂ 4) (D.metric g) (restricted t K) a b j →
      NullFace I g t a b (ι ∘ j) := by
  letI := D.charts
  letI := D.manifold
  intro h
  have hd' (p : N) := mfderiv_comp p (D.smooth.mdifferentiable (by simp) (j p))
    (h.smooth.mdifferentiable (by simp) p)
  refine ⟨hd,hg,ht,htime,h.lt,h.values,Topology.IsEmbedding.subtypeVal.comp h.embedding,
    D.smooth.comp h.smooth,D.extensions.comp h.extensions,?_,?_,h.boundary⟩
  · intro p
    rw [hd']
    exact (D.invertible _).injective.comp (h.immersion p)
  · intro p
    obtain ⟨u,hu,hn⟩ := h.null p
    refine ⟨u,hu,fun v => ?_⟩
    rw [hd']
    exact hn v

private theorem volume_congr' {P : Type*} [TopologicalSpace P] [ChartedSpace Plane P]
    [IsManifold 𝓘(ℝ,Plane) ∞ P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    {G G' : BilinearField 𝓘(ℝ,Plane) P} (hg : IsRiemannian 𝓘(ℝ,Plane) G)
    (hg' : IsRiemannian 𝓘(ℝ,Plane) G') (he : G = G') :
    hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) =
      hg'.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) := by
  subst G'
  rfl

variable [IsManifold (𝓡∂ 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

/-- The surface measure does not change under the inclusion of the time cut. -/
theorem faceMeasure_of_cut
    (h : letI := D.charts; NullFace (𝓡∂ 4) (D.metric g) (restricted t K) a b j)
    (h' : NullFace I g t a b (ι ∘ j)) :
    letI := D.charts
    letI := D.manifold
    h.faceMeasure = h'.faceMeasure := by
  letI := D.charts
  letI := D.manifold
  have ha (s : ℝ) : h.area s = h'.area s := by
    letI := (h'.charts s).charted
    letI := (h'.charts s).manifold
    letI : SecondCountableTopology (Section (t ∘ (ι ∘ j)) s) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let k := j ∘ (Subtype.val : Section (t ∘ (ι ∘ j)) s → N)
    have hk : ContMDiff 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ k := h.smooth.comp (h'.charts s).smooth
    have hG : inducedField 𝓘(ℝ,Plane) (𝓡∂ 4) k (D.metric g) =
        inducedField 𝓘(ℝ,Plane) I (ι ∘ k) g := by
      funext p
      ext u v
      have he := mfderiv_comp p (D.smooth.mdifferentiable (by simp) (k p))
        (hk.mdifferentiable (by simp) p)
      exact congrArg₂ (fun x y => g (k p).val x y) (DFunLike.congr_fun he u).symm
        (DFunLike.congr_fun he v).symm
    exact @volume_congr' (Section (t ∘ (ι ∘ j)) s) _ (h'.charts s).charted
      (h'.charts s).manifold _ _ _ _ _ (h.section_metric s) (h'.section_metric s) hG
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [(h.disintegrate hf).2,(h'.disintegrate hf).2]
  refine lintegral_congr fun s => ?_
  refine Eq.trans ?_ (congrArg (fun μ : Measure (Section (t ∘ (ι ∘ j)) s) =>
    ∫⁻ q, f q.val * ENNReal.ofReal ((lapse I g t ∘ ι ∘ j) q.val) ∂μ) (ha s))
  refine lintegral_congr fun p => ?_
  exact congrArg (fun r => f p.val * ENNReal.ofReal r)
    (D.lapse h'.metric ((Coarea.scalar_contMDiff h'.clock).of_le (by simp)) (j p.val))

end Cut

/-! ### The faces of a reference slab -/

/-- The parametrization of a set by an embedded null hypersurface over the times `[a,b]`, with
boundary in the two caps. -/
structure FaceModel (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ) (a b : ℝ)
    (S : Set M) where
  N : Type w
  [topology : TopologicalSpace N]
  [charts : ChartedSpace (EuclideanHalfSpace 3) N]
  [manifold : IsManifold (𝓡∂ 3) ∞ N]
  [measurable : MeasurableSpace N]
  [borel : BorelSpace N]
  [countable : SecondCountableTopology N]
  map : N → M
  null : NullFace I g t a b map
  range : Set.range map = S

attribute [instance] FaceModel.topology FaceModel.charts FaceModel.manifold FaceModel.measurable
  FaceModel.borel FaceModel.countable

end Curvature.Recovery

namespace Curvature.Cartan.ReferenceSlab

open Angular (Sphere)
open Atoms (NullFace)
open Connection (Setting)
open Harmonic (X)
open Recovery (ClosedCut FaceFamily FaceModel)
open Strategy (Sign)
open Temporal (Leaf inclusion)
open TimeCut (Cut restricted)

universe w

variable {E H : Type*} {M : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Domain}
  {a : J} {b : ℝ} [∀ s : J, ChartedSpace X (Leaf J t s)]
  [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] {Ψ : ℝ × Leaf J t a → M}
  (h : ReferenceSlab C J a b Ψ) [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [Nonempty M] (Φ : FaceFamily I g t) (K : ClosedCut J.toInterval) (x : Sign × Sphere × ℝ)

/-- Over a cut of positive length every face is an embedded null hypersurface with boundary in the
caps. The normalized generator is `ℓ`, the tangent space is `ℓ^⊥`, the measure is `n dt dA_t` and
the gradient along the sections is `∇_P`. -/
theorem face_model (hK : K.left < K.right) :
    ∃ F : FaceModel I g t K.left K.right
        {p | t p ∈ Icc K.left K.right ∧ Φ.u x.1 (p,x.2.1) = x.2.2},
      (∀ q, F.null.L q = Φ.generator x.1 x.2.1 (F.map q)) ∧
      (∀ q, LinearMap.range (mfderiv (𝓡∂ 3) I F.map q).toLinearMap =
        LinearMap.ker (g (F.map q) (Φ.generator x.1 x.2.1 (F.map q))).toLinearMap) ∧
      F.null.faceMeasure.map F.map = h.framed.faceMeasure h.long Φ K x ∧
      ∀ φ, SmoothScalar I φ → ∀ q, F.null.sectionGradient (φ ∘ F.map) q =
        √(g (F.map q) (Φ.sectionGradient x.1 x.2.1 φ (F.map q))
          (Φ.sectionGradient x.1 x.2.1 φ (F.map q))) := by
  let σ := x.1.val
  let S : Coarea.SignedPhase (V := X) I g J t (Leaf J t) (inclusion J t) σ
    (fun q => Φ.u x.1 (q,x.2.1)) := Φ.signed (h.framed.temporal h.long) C.clock x.1 x.2.1
  let Q := Time.Domain.closedInterval hK
  have hQ : Q.carrier ⊆ J.carrier := K.subset
  let D := TimeCut.restrict h.space (K := Q) hQ
  letI := D.charts
  letI := D.manifold
  letI := TimeCut.leafCharts (t := t) (K := Q) (J := J) hQ
  letI := TimeCut.leafManifold (t := t) (K := Q) (J := J) hQ
  let a := Coarea.SignedPhase.cut D h.space hQ S
  letI := (a.null.faceAtlas (-σ * x.2.2)).charted
  letI := (a.null.faceAtlas (-σ * x.2.2)).manifold
  letI := Coarea.sheet_countable
    (Coarea.oriented σ ((fun q => Φ.u x.1 (q,x.2.1)) ∘ (Subtype.val : Cut t Q → M))) (-σ * x.2.2)
  let N := a.null.nullFace a.optical D.atlas hK rfl (-σ * x.2.2)
  let F₀ := Recovery.nullFace_of_cut D C.dim C.metric C.clock C.timelike N
  have hT := h.framed.temporal h.long
  have hf := Φ.fields hT C.clock x.1 x.2.1
  let f : Coarea.Sheet (Coarea.oriented σ
      ((fun q => Φ.u x.1 (q,x.2.1)) ∘ (Subtype.val : Cut t Q → M))) (-σ * x.2.2) → M :=
    fun q => q.val.val
  have hu (q) : Φ.u x.1 (f q,x.2.1) = x.2.2 := (a.level x.2.2).ge q.property
  have hL (q) : F₀.L q = Φ.generator x.1 x.2.1 (f q) := by
    refine (F₀.unique q _ (fun v => ?_) ?_).symm
    · have hc := level_tangent_in_kernel S.smooth_u (F₀.smooth.mdifferentiable (by simp) q) hu v
      have hd := (Φ.differential hT C.clock x.1 x.2.1 (f q) _).symm.trans hc
      exact (mul_eq_zero.mp hd).resolve_left
        (mul_ne_zero S.sign_ne (Φ.positive x.1 x.2.1 (f q)).ne')
    · exact (C.metric.symm _ _ _).trans (Φ.generator_null hT x.1 x.2.1 (f q)).2
  refine ⟨⟨_,f,F₀,?_⟩,hL,fun q => ?_,?_,fun φ hφ q => ?_⟩
  · ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q.val.property,hu q⟩
    · rintro ⟨hp,hv⟩
      exact ⟨⟨⟨p,hp⟩,(a.level x.2.2).le hv⟩,rfl⟩
  · rw [← hL q]
    exact F₀.tangent_eq_ker q
  · refine Eq.trans ?_ (S.null.cut_measure D h.space hQ (-σ * x.2.2))
    refine congrArg (Measure.map _) ?_
    exact (Recovery.faceMeasure_of_cut D N F₀).symm.trans
      (a.null.nullFace_measure a.optical D.atlas hK rfl (-σ * x.2.2))
  · refine (F₀.sectionGradient_eq hφ q).trans ?_
    have hz : F₀.screenGradient φ q = S.null.angular φ (f q) :=
      F₀.screenGradient_eq (n := S.null.N (f q)) ((hL q).trans (hf _).2.symm)
    rw [hz,← Φ.sectionGradient_eq hT C.clock x.1 x.2.1 φ (f q)]
    rfl

end Curvature.Cartan.ReferenceSlab
