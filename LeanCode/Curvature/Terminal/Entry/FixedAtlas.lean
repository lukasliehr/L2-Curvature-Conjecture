import Curvature.Final.CoreCover
import Curvature.Graph.AEAtlas.Entries
import Curvature.Green.CompactCaps
import Curvature.WaveAtlas.Input
import Curvature.WaveAtlas.Restricted.Translation

/-!
# Assembly of a fixed controlled atlas

Lemma `st:fd204-2:fixed-atlas`. The end chart is cut to the labels beyond
the larger radius, and finitely many core charts cover the compact cap which
reaches three units further. The translated end charts have the comparison of
the end chart, since a translation has identity derivative. Each constant of
the atlas is the maximum of a given bound and a bound of the core cover, so
one atlas serves all the data of the family.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Entry

open Final (CoreCharts UniformCover core_cover)
open Green (endCap endTail)
open Harmonic (X metricMatrix)
open Weighted (weightedNorm unweightedNorm exterior)
open Weighted.TensorChange (Comparable)
open WaveAtlas (ChartExtension Layout array derivative deviation higherSize)

local notation "S₃" => 𝓘(ℝ,X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {Φ : OpenPartialHomeomorph Y X} {a : ℝ}

/-! ### The end chart beyond a larger radius -/

/-- The restriction of an end chart to the labels beyond radius `a`. -/
def tailChart (Φ : OpenPartialHomeomorph Y X) (a : ℝ) : OpenPartialHomeomorph Y X :=
  (Φ.symm.restrOpen (exterior a) (exterior a).isOpen).symm

omit [ChartedSpace X Y] in
theorem tailChart_source : (tailChart Φ a).source = endTail Φ a := rfl

omit [ChartedSpace X Y] in
theorem tailChart_coe : ⇑(tailChart Φ a) = Φ := rfl

omit [ChartedSpace X Y] in
theorem tailChart_symm : ⇑(tailChart Φ a).symm = Φ.symm := rfl

omit [ChartedSpace X Y] in
theorem tailChart_target (h : (exterior a : Set X) ⊆ Φ.target) :
    (tailChart Φ a).target = (exterior a : Set X) := inter_eq_right.mpr h

theorem tailChart_atlas [IsManifold S₃ ∞ Y] (h : Φ ∈ maximalAtlas S₃ ∞ Y) :
    tailChart Φ a ∈ maximalAtlas S₃ ∞ Y := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨(contMDiffOn_of_mem_maximalAtlas h).mono fun _ hx => hx.1,
    (contMDiffOn_symm_of_mem_maximalAtlas h).mono fun _ hx => hx.1⟩

/-- The labels with the end chart beyond radius `a` and core charts of scale one. -/
def fixedLayout [IsManifold S₃ ∞ Y] {N : ℕ} (hΦ : Φ ∈ maximalAtlas S₃ ∞ Y) (ha : 1 ≤ a)
    (ht : (exterior a : Set X) ⊆ Φ.target) (hc : IsCompact (endCap Φ a))
    (A : CoreCharts (endCap Φ (a+3)) N) : Layout Y 1 a N where
  r_mem := ⟨one_pos,le_rfl⟩
  R_ge := ha
  K := endCap Φ a
  compact := hc
  Φ := tailChart Φ a
  end_atlas := tailChart_atlas hΦ
  end_source := (compl_compl _).symm
  end_target := tailChart_target ht
  φ := A.chart
  core_atlas := A.atlas
  core_target i := by rw [A.target i,mul_one]
  cover := by
    refine subset_trans ?_ A.cover
    rintro x (hx | ⟨-,-,hx⟩) hh
    · exact hx ⟨hh.1,lt_trans (by linarith) (show a+3 < ‖Φ x‖ from hh.2)⟩
    · exact absurd (show a+3 < ‖Φ x‖ from hh.2)
        (not_lt.mpr (le_trans (show ‖Φ x‖ ≤ a+3*1 from hx) (by linarith)))

/-! ### Constants and the core tests -/

theorem matrix_mono {G : Einstein.Mat 3} {l l' : ℝ} (hl : 0 < l) (h : l ≤ l')
    (hG : Comparable G l⁻¹ l) : Comparable G l'⁻¹ l' := fun u =>
  ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hl h) (sq_nonneg _)).trans (hG u).1,
    (hG u).2.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

variable [IsManifold S₃ ∞ Y] {Q : Set Y} {N : ℕ} {g k : BilinearField S₃ Y}

/-- The matrix norms of the core cover are those of the entry arrays. -/
theorem core_size (A : CoreCharts Q N) (hg : IsRiemannian S₃ g)
    (hk : Atlas.SmoothEntries Initial.basis k) (i : Fin N) (p q : ℕ) :
    unweightedNorm (Weighted.ball 2) p (deviation (A.chart i) g) +
        unweightedNorm (Weighted.ball 2) q (array (A.chart i) k) =
      unweightedNorm (Weighted.ball 2) p (fun x => metricMatrix (A.chart i) g x - 1) +
        unweightedNorm (Weighted.ball 2) q (metricMatrix (A.chart i) k) := by
  have ht : (A.chart i).target = (Weighted.ball 2 : Set X) :=
    (A.target i).trans (WaveAtlas.ball_eq 2).symm
  have hs := (Development.EndCurvature.chart_data hg (A.atlas i)
    ((Tensor.regularOn_ofFormField_iff Initial.basis).mpr hk)).second
  rw [ht] at hs
  have hl := Weighted.classical_localSobolev
    (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))
  exact congrArg₂ (· + ·) (Graph.AEAtlas.unweighted_eq hg (A.atlas i) ht p).symm
    (WaveAtlas.Cut.pack_unweighted WaveAtlas.Cut.pack WaveAtlas.Cut.pack_norm hl)

/-- The first derivatives of the metric entries cost one more order of their deviation. -/
theorem core_higher (A : CoreCharts Q N) (hg : IsRiemannian S₃ g) (i : Fin N) (q : ℕ) :
    higherSize (Weighted.ball 2) (A.chart i) g k q ≤
      2 * (unweightedNorm (Weighted.ball 2) (q+1) (deviation (A.chart i) g) +
        unweightedNorm (Weighted.ball 2) q (array (A.chart i) k)) := by
  have hs := WaveAtlas.deviation_smooth (A.atlas i) (g := g)
    (fun _ h => (Atlas.smooth_entries_iff Initial.basis).mpr (hg.chart_metric h).smooth)
  rw [(A.target i).trans (WaveAtlas.ball_eq 2).symm] at hs
  rw [higherSize,← WaveAtlas.gradient_deviation,mul_add]
  exact add_le_add (WaveAtlas.Spatial.gradient hs q) (le_mul_of_one_le_left zero_le one_le_two)

/-! ### The fixed atlas of a family -/

/-- Uniform tests of a family in one end chart beyond radius `a`: one ellipticity constant, one
bound of the weighted sizes and, at every order, one bound of the unweighted sizes. -/
structure UniformEnd {ι : Type*} (Φ : OpenPartialHomeomorph Y X) (a : ℝ)
    (g k : ι → BilinearField S₃ Y) : Prop where
  elliptic : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ s, ∀ x ∈ exterior a,
    Comparable (metricMatrix Φ (g s) x) Λ⁻¹ Λ
  weighted : ∃ W : ℝ, 0 ≤ W ∧ ∀ s, weightedNorm (exterior a) 2 (-1/2) (deviation Φ (g s)) +
    weightedNorm (exterior a) 1 (-3/2) (array Φ (k s)) ≤ ENNReal.ofReal W
  orders : ∀ q, ∃ E : ℝ, 0 ≤ E ∧ ∀ s, higherSize (exterior a) Φ (g s) (k s) q ≤ ENNReal.ofReal E

/-- **Assembly of a fixed controlled atlas.** Finitely many core charts and the restricted end
chart form one atlas with common constants for all data of the family. -/
theorem fixed_atlas [T2Space Y] {ι κ : Type*} {g k : ι → BilinearField S₃ Y}
    (hg : ∀ s, IsRiemannian S₃ (g s)) (hk : ∀ s, Atlas.SmoothEntries Initial.basis (k s))
    {R R₂ : ℝ} (hR : 1 ≤ R) (hR₂ : R < R₂) (hΦ : Φ ∈ maximalAtlas S₃ ∞ Y)
    (ht : Φ.target = (exterior R : Set X)) (h₂ : IsCompact (endCap Φ R₂))
    (h₅ : IsCompact (endCap Φ (R₂+3))) {ξ : κ → OpenPartialHomeomorph Y X}
    (hc : UniformCover (endCap Φ (R₂+3)) g k ξ) (he : UniformEnd Φ R₂ g k) :
    ∃ (N : ℕ) (L : Layout Y 1 R₂ N) (Λ M : ℝ), 1 ≤ Λ ∧ 0 ≤ M ∧
      L.K = endCap Φ R₂ ∧ L.Φ = tailChart Φ R₂ ∧ (∀ i, Nonempty (ChartExtension (L.φ i))) ∧
      (∀ s, L.Controlled (g s) Λ) ∧
      (∀ s, ∀ x ∈ exterior R₂, Comparable (metricMatrix L.Φ (g s) x) Λ⁻¹ Λ) ∧
      (∀ s, L.MixedBound (g s) (k s) M) ∧
      ∀ q, ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
        higherSize (exterior R₂) L.Φ (g s) (k s) q ≤ ENNReal.ofReal C ∧
        ∀ i, higherSize (Weighted.ball 2) (L.φ i) (g s) (k s) q ≤ ENNReal.ofReal C := by
  have hin : (exterior R₂ : Set X) ⊆ Φ.target := by
    rw [ht]
    exact fun _ hx => hR₂.trans hx
  obtain ⟨N,A,-,⟨Λ₁,h₁,hc₁⟩,hD⟩ := core_cover h₅
    (Green.cap_nonempty ht (by linarith) (by linarith)) hg hk hc
  obtain ⟨Λ₂,h₃,hc₂⟩ := he.elliptic
  obtain ⟨W,hW,hw⟩ := he.weighted
  choose E hE hq using he.orders
  choose D hD₀ hD using hD
  let L := fixedLayout hΦ (hR.trans hR₂.le) hin h₂ A
  have hcore (q : ℕ) (s : ι) (i : Fin N) :
      unweightedNorm (Weighted.ball 2) (q+1) (deviation (A.chart i) (g s)) +
        unweightedNorm (Weighted.ball 2) q (array (A.chart i) (k s)) ≤ ENNReal.ofReal (D q) :=
    (core_size A (hg s) (hk s) i (q+1) q).trans_le (hD q s i)
  have hend (s : ι) (x : X) (hx : x ∈ exterior R₂) :
      Comparable (metricMatrix L.Φ (g s) x) (max Λ₁ Λ₂)⁻¹ (max Λ₁ Λ₂) :=
    matrix_mono (zero_lt_one.trans_le h₃) (le_max_right _ _) (hc₂ s x hx)
  refine ⟨N,L,max Λ₁ Λ₂,max (D 2) (W+E 2),h₁.trans (le_max_left _ _),
    (hD₀ 2).trans (le_max_left _ _),rfl,rfl,fun i => ⟨A.extension i⟩,
    fun s => ⟨h₁.trans (le_max_left _ _),?_⟩,hend,fun s => ⟨(hD₀ 2).trans (le_max_left _ _),?_,?_⟩,
    fun q => ⟨max (E q) (2*D q),(hE q).trans (le_max_left _ _),fun s => ⟨?_,fun i => ?_⟩⟩⟩
  · rintro (i|p) x hx
    · refine matrix_mono (zero_lt_one.trans_le h₁) (le_max_left _ _) (hc₁ s i x ?_)
      rw [← A.target i]
      exact hx
    · have hx' : x ∈ ball (0:X) (2*1) := hx
      rw [show L.chart (.inr p) = L.translated p from rfl,L.translated_matrix p hx' (g s)]
      refine hend s _ ?_
      have hh := L.shifted p x hx'
      rwa [L.end_target] at hh
  · intro i
    rw [Layout.coreSize,mul_one]
    exact (hcore 2 s i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · rw [Layout.mixedSize,add_assoc]
    refine (add_le_add (hw s) (hq 2 s)).trans ?_
    rw [← ENNReal.ofReal_add hW (hE 2)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · exact (hq q s).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · refine (core_higher A (hg s) i q).trans ((mul_le_mul_right (hcore q s i) 2).trans ?_)
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- The fixed atlas of a family of maximal vacuum data on one noncompact label manifold, in the
form of the common input of the forward construction. The sizes are chosen order by order. -/
theorem fixed_input [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]
    {ι κ : Type*} {g k : ι → BilinearField S₃ Y} (hg : ∀ s, IsRiemannian S₃ (g s))
    (hc₀ : ∀ s, (hg s).LengthComplete) (hk : ∀ s, Atlas.SmoothEntries Initial.basis (k s))
    (hsymm : ∀ s p v w, k s p v w = k s p w v) (hv : ∀ s, Initial.Constraints (hg s) (k s))
    {R R₂ : ℝ} (hR : 1 ≤ R) (hR₂ : R < R₂) (hΦ : Φ ∈ maximalAtlas S₃ ∞ Y)
    (ht : Φ.target = (exterior R : Set X)) (h₂ : IsCompact (endCap Φ R₂))
    (h₅ : IsCompact (endCap Φ (R₂+3))) {ξ : κ → OpenPartialHomeomorph Y X}
    (hc : UniformCover (endCap Φ (R₂+3)) g k ξ) (he : UniformEnd Φ R₂ g k) :
    ∃ (N : ℕ) (L : Layout Y 1 R₂ N) (Λ M : ℝ) (B : ℕ → ℝ) (P : WaveAtlas.Input L ι Λ M B),
      P.g = g ∧ P.k = k ∧
      (∀ s, P.datum s = ⟨Y,g s,hg s,hc₀ s,k s,hk s,hsymm s,hv s⟩) ∧
      L.K = endCap Φ R₂ ∧ L.Φ = tailChart Φ R₂ ∧
      ∀ s, ∀ x ∈ exterior R₂, Comparable (metricMatrix L.Φ (g s) x) Λ⁻¹ Λ := by
  obtain ⟨N,L,Λ,M,hΛ,hM,hK,hL,hx,hcon,hend,hm,hq⟩ := fixed_atlas hg hk hR hR₂ hΦ ht h₂ h₅ hc he
  choose B hB hq using hq
  exact ⟨N,L,Λ,M,B,{
    lower := hΛ
    extension := fun i => (hx i).some
    size := hM
    higher := hB
    g := g
    k := k
    metric := hg
    complete := hc₀
    regular := hk
    symmetric := hsymm
    constraints := hv
    controlled := hcon
    mixed := hm
    core_orders := fun s i j => by
      rw [mul_one]
      exact (hq j s).2 i
    end_orders := fun s j => (hq j s).1 },rfl,rfl,fun _ => rfl,hK,hL,hend⟩

end Curvature.Terminal.Entry
