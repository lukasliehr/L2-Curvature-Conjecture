import Curvature.Geometry.ManifoldJets
import Curvature.Geometry.Contraction

/-!
# Ambient curvature jets and observer contractions

A smooth tensor field is given here by its actual values on the manifold with
smooth local extensions in extended charts. All jet values below are computed
from the metric. A representative is chosen at each point, and the computation
is proved equal to the one in every other chart.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart Observer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]

/-- The extension convention for maps, including chart transitions when `Φ = id`. -/
def HasChartExtensions (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (Φ : M → N) : Prop :=
  ∀ (p a : M) (b : N), p ∈ (extChartAt I a).source → Φ p ∈ (extChartAt J b).source →
    ∃ (f : E → F) (W : Set E), ChartRepresentative I J Φ a b p f W

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Symmetry, nondegeneracy and the componentwise local smoothness convention
for a metric of either signature. -/
structure SmoothMetric (I : ModelWithCorners ℝ E H) (g : BilinearField I M) : Prop where
  symm : ∀ p u v, g p u v = g p v u
  nondegenerate : ∀ p, Function.Injective (g p)
  entries : ∀ p a, p ∈ (extChartAt I a).source →
    HasSmoothEntriesAt I (finBasis ℝ E) g a p

variable [IsManifold I 1 M] [IsManifold J 1 N]
    {g : BilinearField I M} {h : BilinearField J N}

theorem SmoothMetric.local_extension (hg : SmoothMetric I g) (p a : M)
    (ha : p ∈ (extChartAt I a).source) :
    ∃ (G : E → Form E) (U : Set E), MetricRepresentative I g a p G U := by
  obtain ⟨U, G, hG, _⟩ :=
    exists_metricRepresentative I ha hg.symm (hg.nondegenerate p) (hg.entries p a ha)
  exact ⟨G, U, hG⟩

/-- A representative in the chart centered at `p`. It is only used near `p`. -/
def SmoothMetric.representative (hg : SmoothMetric I g) (p : M) : E → Form E :=
  (hg.local_extension p p (mem_extChartAt_source p)).choose

theorem SmoothMetric.representative_spec (hg : SmoothMetric I g) (p : M) :
    ∃ U, MetricRepresentative I g p p (hg.representative p) U :=
  (hg.local_extension p p (mem_extChartAt_source p)).choose_spec

/-- All-covariant curvature and its ambient covariant derivatives. -/
def SmoothMetric.jet (hg : SmoothMetric I g) (j : ℕ) (p : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (4 + j) => TangentSpace I p) ℝ :=
  jetInChart I p (hg.representative p) j p

/-- Any smooth representative in any compatible extended chart computes the same jet. -/
theorem SmoothMetric.jet_eq (hg : SmoothMetric I g)
    (hatlas : HasChartExtensions I I (id : M → M)) {p a : M} {G : E → Form E} {U : Set E}
    (hG : MetricRepresentative I g a p G U) (j : ℕ) :
    hg.jet j p = jetInChart I a G j p := by
  obtain ⟨_, hP⟩ := hg.representative_spec p
  obtain ⟨_, _, hF⟩ := hatlas p p a hP.source hG.source
  exact hP.jet_eq hG hF j

/-- A single open representative gives the jet at all points of its chart domain.
This is the local formula for the field, including along an included face. -/
theorem SmoothMetric.jet_on (hg : SmoothMetric I g)
    (hatlas : HasChartExtensions I I (id : M → M)) {p a : M} {G : E → Form E} {U : Set E}
    (hG : MetricRepresentative I g a p G U) (j : ℕ) {z : M}
    (hz : z ∈ (extChartAt I a).source) (hu : extChartAt I a z ∈ U)
    (v : Fin (4 + j) → TangentSpace I z) :
    hg.jet j z v = curvatureJet G j (extChartAt I a z) (fun i => chartD I a z (v i)) := by
  rw [hg.jet_eq hatlas (show MetricRepresentative I g a z G U from
    ⟨hz, hu, hG.metric, hG.agrees⟩)]
  rfl

/-- `st:fm203-1:isometry`, curvature identity in all slots. No relation between clocks
is needed for this part. Both endpoints and a face mapped into an interior cut
are covered by the same hypotheses. -/
theorem SmoothMetric.jet_map (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    {Φ : M → N} (hΦ : MDifferentiable I J Φ) (he : HasChartExtensions I J Φ)
    (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    (j : ℕ) (p : M) (v : Fin (4 + j) → TangentSpace I p) :
    hg.jet j p v = hh.jet j (Φ p) (fun i => mfderiv I J Φ p (v i)) := by
  obtain ⟨_, hG⟩ := hg.representative_spec p
  obtain ⟨_, hH⟩ := hh.representative_spec (Φ p)
  obtain ⟨_, _, hF⟩ := he p p (Φ p) hG.source hH.source
  exact hF.curvatureJet_map hG hH hΦ hdim hiso j v

/-- Pullback equality of nondegenerate metrics forces invertibility of the
differential in equal finite dimensions. -/
theorem SmoothMetric.differential_invertible (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    {Φ : M → N} (hΦ : MDifferentiable I J Φ) (he : HasChartExtensions I J Φ)
    (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v)) (p : M) :
    (mfderiv I J Φ p).IsInvertible := by
  obtain ⟨_, hG⟩ := hg.representative_spec p
  obtain ⟨_, hH⟩ := hh.representative_spec (Φ p)
  obtain ⟨f, _, hF⟩ := he p p (Φ p) hG.source hH.source
  obtain ⟨_, hp, P⟩ := hF.metric_pullback hG hH hΦ hdim hiso
  have ha := chartD_invertible I hG.source
  have hb := chartD_invertible J hH.source
  have hl := P.invertible hp
  have hc : mfderiv I J Φ p = (chartD J (Φ p) (Φ p)).inverse.comp
      ((fderiv ℝ f (extChartAt I p p)).comp (chartD I p p)) := by
    ext v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hF.deriv hG.source hF.mem (hΦ p), hb.inverse_apply_self]
  rw [hc]
  exact hb.inverse.comp (hl.comp ha)

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ']

/-- The squared observer length of an ambient curvature jet. The basis gives coordinates
for evaluation, with independence of these coordinates established by contraction. -/
def SmoothMetric.observerSq (hg : SmoothMetric I g) (j : ℕ) {p : M}
    (T : TangentSpace I p) (c : Basis κ ℝ (TangentSpace I p)) : ℝ :=
  contract (form (g p).toBilinForm T) c (hg.jet j p).toMultilinearMap (hg.jet j p).toMultilinearMap

theorem SmoothMetric.observerSq_nonneg (hg : SmoothMetric I g) (j : ℕ) {p : M}
    {T : TangentSpace I p} (hT : g p T T = -1)
    {b : Basis ι ℝ (TangentSpace I p)} {t : ι} (hb : LorentzFrame (g p).toBilinForm b t)
    (c : Basis κ ℝ (TangentSpace I p)) : 0 ≤ hg.observerSq j T c := by
  obtain ⟨_, rfl, hB⟩ := hb.adapt (hg.symm p) hT
  exact hB.ortho.contract_nonneg c _

/-- The squared length is preserved when the observer is transported by the same
map as the ambient slots. No agreement of the chosen bases is assumed. -/
theorem SmoothMetric.observerSq_map (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    {Φ : M → N} (hΦ : MDifferentiable I J Φ) (he : HasChartExtensions I J Φ)
    (hdim : finrank ℝ E = finrank ℝ F)
    (hiso : ∀ z u v, g z u v = h (Φ z) (mfderiv I J Φ z u) (mfderiv I J Φ z v))
    (j : ℕ) {p : M} {T : TangentSpace I p} (hT : g p T T = -1)
    {b : Basis ι ℝ (TangentSpace I p)} {t : ι} (hb : LorentzFrame (g p).toBilinForm b t)
    (c : Basis κ ℝ (TangentSpace I p)) (d : Basis κ' ℝ (TangentSpace J (Φ p))) :
    hg.observerSq j T c = hh.observerSq j (mfderiv I J Φ p T) d := by
  obtain ⟨L, hL⟩ := hg.differential_invertible hh hΦ he hdim hiso p
  have hP (v : TangentSpace I p) : L v = mfderiv I J Φ p v := DFunLike.congr_fun hL v
  have hi (u v : TangentSpace I p) : (g p).toBilinForm u v =
      (h (Φ p)).toBilinForm (L.toLinearEquiv u) (L.toLinearEquiv v) := by
    change g p u v = h (Φ p) (L u) (L v)
    rw [hP, hP, hiso]
  rw [← hP T]
  apply hb.observer_contract_map (hg.symm p) hT hi c d
  intro v
  change hg.jet j p v = hh.jet j (Φ p) (fun i => L (v i))
  simp_rw [hP]
  exact hg.jet_map hh hΦ he hdim hiso j p v

end Curvature
