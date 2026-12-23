import Curvature.Recovery.Datum.Contraction
import Curvature.Recovery.Order.Budget

/-!
# The coarea estimate on the faces of signed phases

Lemma `st:fm178-1:signed-coarea`. The levels of the phases carry the measures `n dt dA_t` of the
null settings, for which the coarea formula is Proposition `sc:coarea:null-measures`. The estimate
is stated for the levels of the phases of the data, for signed optical phases, whose faces are the
ones of the bootstrap norms, and for the faces of a framed slab over a cut.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Angular (Sphere)
open Coarea (NullSetting SignedPhase TemporalSlab)
open Connection (Setting)
open Harmonic (X)
open Strategy (Sign)

section Slab

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M}
  {T : Time.Domain} {t : M → ℝ} {P : T → Type*} [∀ r, TopologicalSpace (P r)]
  [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} [IsManifold I ∞ M]
  (h : TemporalSlab (V := V) I g T t P j) (hs : SmoothScalar I t) (Φ : SignedPhases I g t)

namespace SignedPhases

include h hs in
/-- At a fixed angle a phase with nonzero slice gradient is a null setting of the slab. -/
theorem null (σ : Sign) (θ : Sphere) :
    NullSetting (V := V) I g T t P j fun q => Φ.u σ (q,θ) where
  toTemporalSlab := h
  smooth_t := hs
  smooth_u := (Φ.smooth σ).fixed θ
  regular p := (positive_iff h _ p).mp (Φ.positive σ θ p)

include h in
/-- The components of the phase derivative along a smooth spatial frame are continuous in the point
and the angle. -/
theorem continuous_component {e : Fin 3 → ∀ p : M, TangentSpace I p}
    (he : ∀ i, SmoothField I (e i)) (ht : ∀ i p, mvfderiv I t p (e i p) = 0) (σ : Sign)
    (i : Fin 3) : Continuous fun w : M × Sphere => Φ.component σ w.1 w.2 (e i w.1) := by
  have hc : (fun w : M × Sphere => Φ.component σ w.1 w.2 (e i w.1)) =
      fun w => mvfderiv I (fun q => Φ.u σ (q,w.2)) w.1 (e i w.1) :=
    funext fun w => Φ.component_eq h σ w.2 (ht i w.1)
  rw [hc]
  exact (Coarea.scalar_contMDiff ((Φ.smooth σ).partial_field (he i))).continuous

variable [FiniteDimensional ℝ V] [MeasurableSpace M] [BorelSpace M]
  [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
  [∀ r, SecondCountableTopology (P r)]

/-- The measure `n dt dA_t` of the level `u_σ(·,θ) = v`, as a measure on the slab. -/
def levelFace (σ : Sign) (θ : Sphere) (v : ℝ) : Measure M :=
  ((Φ.null h hs σ θ).nuL v).map Subtype.val

variable [SecondCountableTopology M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V]
  [BorelSpace V] {ι : Type*} [Fintype ι] [DecidableEq ι] (a : OrthonormalBasis ι ℝ E)

/-- The measures `n dt dA_t` satisfy the coarea formula `dV = b dv dν`. -/
def levels : Φ.LevelMeasures (h.dV a) where
  face := Φ.levelFace h hs
  level σ θ v := by
    have hm : MeasurableSet {p | Φ.u σ (p,θ) = v} :=
      (isClosed_eq (Coarea.scalar_contMDiff ((Φ.smooth σ).fixed θ)).continuous
        continuous_const).measurableSet
    exact (ae_map_iff measurable_subtype_coe.aemeasurable hm).mpr (.of_forall fun q => q.property)
  coarea σ θ f hf := by
    have D := (Φ.null h hs σ θ).volume_disintegration a
    refine (D.disintegrate f hf).trans (lintegral_congr fun v => ?_)
    exact (lintegral_map (hf.mul D.measurable.ennreal_ofReal) measurable_subtype_coe).symm

/-- The faces of signed optical phases satisfy the coarea formula `dV = b dv dν`. -/
def signedLevels (S : ∀ σ : Sign, ∀ θ,
    SignedPhase (V := V) I g T t P j σ.val fun q => Φ.u σ (q,θ)) : Φ.LevelMeasures (h.dV a) where
  face σ θ v := (S σ θ).face v
  level σ θ v := (S σ θ).face_level v
  coarea σ θ f hf := by
    have D := (S σ θ).null.volume_disintegration a
    let φ : ℝ → ℝ≥0∞ := fun s => ∫⁻ q : Coarea.Sheet (Coarea.oriented σ.val
      fun q => Φ.u σ (q,θ)) s, f q.val * ENNReal.ofReal ((S σ θ).null.b q.val) ∂(S σ θ).null.nuL s
    have h₁ : ∫⁻ s, φ s = ∫⁻ v, φ (-σ.val * v) := by
      rcases σ.property with hσ | hσ
      · simp only [hσ,neg_neg,one_mul]
      · simp only [hσ,neg_mul,one_mul]
        exact (lintegral_neg_eq_self φ).symm
    refine (D.disintegrate f hf).trans (h₁.trans (lintegral_congr fun v => ?_))
    refine (lintegral_map (hf.mul D.measurable.ennreal_ofReal) measurable_subtype_coe).symm.trans ?_
    exact lintegral_congr fun p =>
      congrArg (fun r => f p * ENNReal.ofReal r) ((S σ θ).null_b p)

end SignedPhases

namespace SignedData

variable [FiniteDimensional ℝ V] [MeasurableSpace M] [BorelSpace M]
  [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
  [∀ r, SecondCountableTopology (P r)] [SecondCountableTopology M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace V] [BorelSpace V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a : OrthonormalBasis ι ℝ E} {Φ} {e : Fin 3 → ∀ p : M, TangentSpace I p} {K : Set ℝ} {U : M → ℝ}
  {h} (D : SignedData Φ (h.dV a) e T.carrier K U) (he : ∀ i, SmoothField I (e i))
  (ht : ∀ i p, mvfderiv I t p (e i p) = 0) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {Ω : Set M}
  (hΩ : MeasurableSet Ω) (hK : Ω ⊆ t ⁻¹' K) {Q : Fin 3 → M → F}
  (hQ : ∀ i, Measurable (Ω.restrict (Q i))) {L : ℝ≥0∞} {k : ℝ}
  (hb : ∀ σ θ, ∀ p ∈ Ω, (Φ.b σ p θ)⁻¹ ≤ k)
include he ht hΩ hK hQ hb

/-- **Lemma** `st:fm178-1:signed-coarea`. Let `Ω` be a Borel set over the cut and let `V^a` be Borel
fields on `Ω`. If the normal contractions `Σ_a V^a (N_σ)_a` have norms at most `L` on every face of
the phases behind the birth of the label, then the contraction `Σ_a V^a e_a U` and the integral of
the absolute contracted radial integrand have `L²(Ω,dV)` norms at most `2√2π√K_b L p_U`. The times
of the slab are at most its right endpoint, so the faces need no upper time cut. -/
theorem signed_coarea (hL : ∀ γ θ v, eLpNorm (Φ.normalPart e Q (D.sign γ) θ) 2
      ((Φ.levelFace h hs (D.sign γ) θ v).restrict (Ω ∩ {p | D.birth γ ≤ t p})) ≤ L) :
    eLpNorm (fun p => ∑ i, mvfderiv I U p (e i p) • Q i p) 2 ((h.dV a).restrict Ω) ≤
        ENNReal.ofReal (2 * √2 * Real.pi * √k) * L * ENNReal.ofReal D.budget ∧
      eLpNorm (fun p => ∫⁻ z, D.contracted Q p z ∂D.labels.ν.prod Angular.σ) 2
          ((h.dV a).restrict Ω) ≤
        ENNReal.ofReal (2 * √2 * Real.pi * √k) * L * ENNReal.ofReal D.budget := by
  haveI := (h.dV_properties a).2.2
  exact D.coarea_bound (Φ.levels h hs a) h.clock.continuous.measurable
    (Φ.continuous_component h he ht) hΩ hK hQ hL hb

/-- The estimate for the faces of signed optical phases. -/
theorem optical_coarea (S : ∀ σ : Sign, ∀ θ,
      SignedPhase (V := V) I g T t P j σ.val fun q => Φ.u σ (q,θ))
    (hL : ∀ γ θ v, eLpNorm (Φ.normalPart e Q (D.sign γ) θ) 2
      (((S (D.sign γ) θ).face v).restrict (Ω ∩ {p | D.birth γ ≤ t p})) ≤ L) :
    eLpNorm (fun p => ∑ i, mvfderiv I U p (e i p) • Q i p) 2 ((h.dV a).restrict Ω) ≤
        ENNReal.ofReal (2 * √2 * Real.pi * √k) * L * ENNReal.ofReal D.budget ∧
      eLpNorm (fun p => ∫⁻ z, D.contracted Q p z ∂D.labels.ν.prod Angular.σ) 2
          ((h.dV a).restrict Ω) ≤
        ENNReal.ofReal (2 * √2 * Real.pi * √k) * L * ENNReal.ofReal D.budget := by
  haveI := (h.dV_properties a).2.2
  exact D.coarea_bound (Φ.signedLevels h a S) h.clock.continuous.measurable
    (Φ.continuous_component h he ht) hΩ hK hQ hL hb

end SignedData

end Slab

section Framed

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (hJ : Long J) (Φ : FaceFamily I g t) (K : ClosedCut J)
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

namespace FramedSlab

/-- The full faces of a framed slab satisfy the coarea formula. -/
def levels : Φ.toSignedPhases.LevelMeasures (h.slabVolume hJ) where
  face σ θ v := (Φ.signed (h.temporal hJ) C.clock σ θ).face v
  level σ θ v := (Φ.signed (h.temporal hJ) C.clock σ θ).face_level v
  coarea σ θ f hf := by
    letI : MeasurableSpace E := _root_.borel E
    haveI : BorelSpace E := ⟨rfl⟩
    rw [h.slabVolume_eq hJ (stdOrthonormalBasis ℝ E)]
    exact (Φ.toSignedPhases.signedLevels (h.temporal hJ) (stdOrthonormalBasis ℝ E)
      (Φ.signed (h.temporal hJ) C.clock)).coarea σ θ hf

theorem slabVolume_sigmaFinite : SigmaFinite (h.slabVolume hJ) := by
  letI : MeasurableSpace E := _root_.borel E
  haveI : BorelSpace E := ⟨rfl⟩
  rw [h.slabVolume_eq hJ (stdOrthonormalBasis ℝ E)]
  exact ((h.temporal hJ).dV_properties _).2.2

variable {Φ K} {U : M → ℝ}
  (D : SignedData Φ.toSignedPhases (h.slabVolume hJ) (fun a p => C.e a.succ p) J.carrier
    (Icc K.left K.right) U)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] {Q : Fin 3 → M → F} {L : ℝ≥0∞} {k : ℝ}

/-- The estimate over a cut of a framed slab. The norms of the normal contraction on the faces over
the cut bound the ones behind every birth. -/
theorem cut_coarea (hQ : ∀ i, Measurable (Q i))
    (hL : ∀ σ θ v, eLpNorm (Φ.normalPart (fun a p => C.e a.succ p) Q σ θ) 2
      (h.faceMeasure hJ Φ K (σ,θ,v)) ≤ L)
    (hb : ∀ σ θ p, t p ∈ Icc K.left K.right → (Φ.b σ p θ)⁻¹ ≤ k) :
    eLpNorm (fun p => ∑ i : Fin 3, mvfderiv I U p (C.e i.succ p) • Q i p) 2
        ((h.slabVolume hJ).restrict (t ⁻¹' Icc K.left K.right)) ≤
      ENNReal.ofReal (2 * √2 * Real.pi * √k) * L * ENNReal.ofReal D.budget := by
  haveI := h.slabVolume_sigmaFinite hJ
  have hc : Continuous t := C.clock.mdifferentiable.continuous
  refine (D.coarea_bound (h.levels hJ Φ) hc.measurable
    (Φ.continuous_component (h.temporal hJ) (fun i => C.smooth i.succ) fun i p => C.e_clock i p)
    (hc.measurable measurableSet_Icc) subset_rfl
    (fun i => (hQ i).comp measurable_subtype_coe) (fun γ θ v => ?_) hb).1
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans
    (hL (D.sign γ) θ v)

end FramedSlab

end Framed

end Curvature.Recovery
