import Curvature.LowReference.Bilinear.Radial
import Curvature.Strategy.Provisional.WaveFlux.Region
import Curvature.Strategy.Selected.PrefixNorms

/-!
# The coarea estimate in the labels of a framed product

For `st:fd180-2:bilinear` and `st:fd180-2:regional`. The volume of the wave product is `dV` in the
labels. Lemma `st:fm178-1:signed-coarea` on the full slab with `K_b = 2` bounds the contraction
`Σ_a V^a e_a U` of the derivatives of a scalar with radial data by `4π L p_U`, where L bounds the
norms of `Σ_a V^a (N_σ)_a` on the full faces.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.SignedData

open Angular (Sphere)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M}
  {t : M → ℝ} [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Φ : SignedPhases I g t} {m : Measure M} {e : Fin 3 → ∀ p : M, TangentSpace I p} {J K : Set ℝ}
  {U : M → ℝ}

/-- The coarea estimate on a full slab with `K_b = 2`. The constant is `4π`. -/
theorem full_coarea [SigmaFinite m] (D : SignedData Φ m e J K U) (Λ : Φ.LevelMeasures m)
    (ht : Measurable t) (hK : ∀ p, t p ∈ K)
    (hc : ∀ σ i, Continuous fun w : M × Sphere => Φ.component σ w.1 w.2 (e i w.1))
    {Q : Fin 3 → M → ℝ} (hQ : ∀ i, Measurable (Q i)) {L : ℝ≥0∞}
    (hL : ∀ σ θ v, eLpNorm (Φ.normalPart e Q σ θ) 2 (Λ.face σ θ v) ≤ L)
    (hb : ∀ σ θ p, (Φ.b σ p θ)⁻¹ ≤ 2) :
    eLpNorm (fun p => ∑ i, mvfderiv I U p (e i p) • Q i p) 2 m ≤
      ENNReal.ofReal (4 * Real.pi) * L * ENNReal.ofReal D.budget := by
  have h := (D.coarea_bound (Ω := univ) (Q := Q) (L := L) (k := 2) Λ ht hc .univ
    (fun p _ => hK p) (fun i => (hQ i).comp measurable_subtype_coe)
      (fun γ θ v => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hL _ θ v))
        fun σ θ p _ => hb σ θ p).1
  have e : 2 * √2 * Real.pi * √2 = 4 * Real.pi := by
    have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    linear_combination 2 * Real.pi * this
  rwa [Measure.restrict_univ,e] at h

end Curvature.Recovery.SignedData

namespace Curvature.Recovery.SignedPhases

open Angular (Sphere)
open Coarea (TemporalSlab)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M} {t : M → ℝ}
  [IsManifold I ∞ M] {J : Time.Domain} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
  [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}

/-- The components of the phase derivative along a smooth spatial frame are continuous in the point
and the angle, for a model space with any norm. -/
theorem component_continuous (h : TemporalSlab (V := V) I g J t P j) (Φ : SignedPhases I g t)
    {e : Fin 3 → ∀ p : M, TangentSpace I p} (he : ∀ i, SmoothField I (e i))
    (ht : ∀ i p, mvfderiv I t p (e i p) = 0) (σ : Strategy.Sign) (i : Fin 3) :
    Continuous fun w : M × Sphere => Φ.component σ w.1 w.2 (e i w.1) := by
  have hc : (fun w : M × Sphere => Φ.component σ w.1 w.2 (e i w.1)) =
      fun w => mvfderiv I (fun q => Φ.u σ (q,w.2)) w.1 (e i w.1) :=
    funext fun w => Φ.component_eq h σ w.2 (ht i w.1)
  rw [hc]
  exact (Coarea.scalar_contMDiff ((Φ.smooth σ).partial_field (he i))).continuous

end Curvature.Recovery.SignedPhases

namespace Curvature.Strategy.Provisional

theorem bilinear_sigmaFinite {S : ℝ} (D : ProductSlab.Framed S) (W : ProductSlab.Window S) :
    SigmaFinite (D.vol W) := by
  haveI : IsFiniteMeasure W.dt := ⟨by rw [W.dt_univ]; exact ENNReal.ofReal_lt_top⟩
  rw [D.vol_eq W]
  exact SigmaFinite.withDensity_ofReal _

namespace Geometry

open Angular (Space Sphere)
open Bel (ChartPoint)
open Optical.Lapse (slab)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S d : ℝ} (G : Geometry S d)

theorem lapse_borel : Measurable ((slab S).restrict G.n) :=
  (continuousOn_iff_continuous_restrict.mp G.lapse_smooth.continuousOn).measurable

/-- The volume of the wave product in the labels is `dV = n dt dμ_t`. -/
theorem labelled_vol : (G.labelled.vol G.labelled.full).map incl = G.dV := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hi : Measurable (incl : G.labelled.full.J × Space → ChartPoint) := incl_continuous.measurable
  rw [lintegral_map hf hi,
    G.metricFamily.lintegral_dV G.lapse_borel (hf.comp measurable_subtype_coe)]
  refine (G.labelled.lintegral_vol G.labelled.full (hf.comp hi)).trans ?_
  let F (t : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (G.n (t,x)) * f (t,x) ∂G.leaf t
  have h₁ : (∫⁻ r : G.labelled.full.J, ∫⁻ x, (f ∘ incl) (r,x) *
      ENNReal.ofReal (G.labelled.n G.labelled.full (r,x))
        ∂G.labelled.μ (G.labelled.time G.labelled.full r) ∂G.labelled.full.dt) =
      ∫⁻ r : G.labelled.full.J, F r ∂G.labelled.full.dt := lintegral_congr fun r => by
    rw [WaveFlux.volume_labels,sliceVolume_leaf G.toFramed r.property]
    exact lintegral_congr fun x => by rw [WaveFlux.lapse_labels,mul_comm]; rfl
  exact h₁.trans (ProductSlab.Window.lintegral_dt G.labelled.full F)

theorem labelled_sigmaFinite : SigmaFinite (G.labelled.vol G.labelled.full) :=
  bilinear_sigmaFinite G.labelled.toFramed G.labelled.full

theorem labelled_borel {f : ChartPoint → ℝ} (hf : Measurable ((slab S).restrict f)) :
    Measurable (f ∘ (incl : G.labelled.full.J × Space → ChartPoint)) :=
  hf.comp (g := (slab S).restrict f)
    (f := fun q : G.labelled.full.J × Space =>
      (⟨incl q,incl_mem_slab (B := G.toFramed) q⟩ : slab S)) incl_continuous.measurable.subtype_mk

/-- The norm of a normal contraction on a level of the wave product is the one on the face. -/
theorem radial_face (V : Fin 3 → ChartPoint → ℝ) (σ : Sign) (θ : Sphere) (v : ℝ) :
    eLpNorm (G.radialPhases.normalPart (fun i q => (G.labelled.setting G.labelled.full).e i.succ q)
      (fun a => V a ∘ incl) σ θ) 2 (G.radialLevels.face σ θ v) =
      eLpNorm (fun q => ∑ a, G.phases.unitEntry σ θ a (incl q) * V a (incl q)) 2
        (G.phases.face σ θ v) := by
  have e : MeasurableEmbedding (G.labelled.into G.labelled.full) := MeasurableEmbedding.id
  refine Eq.trans ?_ (congrArg (fun μ => eLpNorm (fun q => ∑ a,
    G.phases.unitEntry σ θ a (incl q) * V a (incl q)) 2 μ) (G.radialLevels_face σ θ v))
  refine Eq.trans ?_ e.eLpNorm_map_measure.symm
  exact congrArg (fun f => eLpNorm f 2 _) (funext fun q => G.radialPhases_normal V σ θ q)

theorem radial_smooth (i : Fin 3) :
    SmoothField A fun q => (G.labelled.setting G.labelled.full).e i.succ q :=
  (G.labelled.setting G.labelled.full).smooth i.succ

theorem radial_tangent (i : Fin 3) (q : G.labelled.full.J × Space) :
    mvfderiv A (Optical.NormalizedPhase.Product.cutClock G.labelled.full.J) q
      ((G.labelled.setting G.labelled.full).e i.succ q) = 0 :=
  (G.labelled.setting G.labelled.full).e_clock i q

theorem radial_components (σ : Sign) (i : Fin 3) :
    Continuous fun w : (G.labelled.full.J × Space) × Sphere =>
      G.radialPhases.component σ w.1 w.2 ((G.labelled.setting G.labelled.full).e i.succ w.1) :=
  Recovery.SignedPhases.component_continuous (G.labelled.slab G.labelled.full) G.radialPhases
    G.radial_smooth G.radial_tangent σ i

theorem radial_clock :
    Measurable (Optical.NormalizedPhase.Product.cutClock G.labelled.full.J) :=
  (Coarea.scalar_contMDiff (G.labelled.setting G.labelled.full).clock).continuous.measurable

/-- The coarea estimate on the wave product. -/
theorem radial_coarea {U : ChartPoint → ℝ} (X : G.RadialData U)
    {V : Fin 3 → ChartPoint → ℝ} (hV : ∀ a, Measurable ((slab S).restrict (V a))) {L : ℝ≥0∞}
    (hb : ∀ σ θ, ∀ z ∈ slab S, G.phases.slope σ θ z ≤ 2)
    (hL : ∀ σ θ v, eLpNorm (fun q => ∑ a, G.phases.unitEntry σ θ a (incl q) * V a (incl q)) 2
      (G.phases.face σ θ v) ≤ L) :
    eLpNorm (fun q => ∑ i : Fin 3, (G.labelled.setting G.labelled.full).d (U ∘ incl) q i •
        (V i ∘ incl) q) 2 (G.labelled.vol G.labelled.full) ≤
      ENNReal.ofReal (4 * Real.pi) * L * ENNReal.ofReal X.budget := by
  haveI := G.labelled_sigmaFinite
  refine X.full_coarea G.radialLevels G.radial_clock (fun q => q.1.property) G.radial_components
    (fun i => G.labelled_borel (hV i)) (fun σ θ v => (G.radial_face V σ θ v).trans_le (hL σ θ v))
      fun σ θ q => ?_
  rw [G.radialPhases_b,inv_inv]
  exact hb σ θ _ (incl_mem_slab (B := G.toFramed) q)

/-- **Lemma** `st:fm178-1:signed-coarea` in the labels, on the full slab and with `K_b = 2`. The
fields are Borel on the slab, and the norms of the normal contractions on the full faces bound the
ones behind every birth. -/
theorem framed_coarea {U : ChartPoint → ℝ} (hU : ContDiffOn ℝ ∞ U (slab S)) (X : G.RadialData U)
    {V : Fin 3 → ChartPoint → ℝ} (hV : ∀ a, Measurable ((slab S).restrict (V a))) {L : ℝ≥0∞}
    (hb : ∀ σ θ, ∀ z ∈ slab S, G.phases.slope σ θ z ≤ 2)
    (hL : ∀ σ θ v, eLpNorm (fun q => ∑ a, G.phases.unitEntry σ θ a (incl q) * V a (incl q)) 2
      (G.phases.face σ θ v) ≤ L) :
    eLpNorm (fun z => ∑ a, G.ds U a z * V a z) 2 G.dV ≤
      ENNReal.ofReal (4 * Real.pi) * L * ENNReal.ofReal X.budget := by
  refine le_of_eq_of_le ?_ (G.radial_coarea X hV hb hL)
  refine (congrArg (fun μ => eLpNorm (fun z => ∑ a, G.ds U a z * V a z) 2 μ)
    G.labelled_vol.symm).trans ?_
  refine (WaveFlux.incl_measurableEmbedding _).eLpNorm_map_measure.trans ?_
  refine congrArg (fun f => eLpNorm f 2 _) (funext fun q => Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (· * V i (incl q)) (congrFun (G.labelled_d hU i) q).symm

end Geometry
end Curvature.Strategy.Provisional
