import Curvature.Connection.Temporal.ProductLeaf
import Curvature.Optical.Estimates.Ordinary
import Curvature.Recovery.Setting.Inputs
import Curvature.Sobolev.SmoothWeak

/-!
# Framed products and scalar Sobolev premises

`st:fd176-1:product`. A framed product over `[a,b]`, `0 < b - a ≤ 1`, is a framed slab with one
global product chart onto `[a,b] × ℝ³`, through both caps. In the chart `∂_t = n T`, the lapse has
values in `[1/2,1]` and the leaf metrics are uniformly comparable with the Euclidean metric. The
leaves are the slices of the chart. The norm of an intersection inside a mixed norm is the norm in
time of the sum of the leaf norms. The scalar Sobolev premises concern functions on a leaf with
locally integrable weak derivatives in the coordinate `x`. The differential is measured in the
dual of the leaf metric.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Connection.Temporal (ProductChart)
open Green (covectorLength)
open Harmonic (X volumeMeasure)
open Optical.NormalData (Event)
open SliceMeasurable (timeMeasure)
open Sobolev (HasWeakGradient)

/-! ### Mixed norms of intersections -/

namespace Leaves

variable {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)] {M κ : Type*}
  [Fintype κ] (ℓ : Leaves J P M) (U : M → κ → ℝ)

/-- The leaf norm of `L^{p₁} ∩ ⋯ ∩ L^{p_h}`, the sum of the leaf norms. -/
def meet (ps : List ℝ≥0∞) (s : J) : ℝ≥0∞ := (ps.map fun p => ℓ.slice p U s).sum

/-- The norm of `L^q_t(L^{p₁} ∩ ⋯ ∩ L^{p_h})`. -/
def mixedMeet (q : ℝ≥0∞) (ps : List ℝ≥0∞) : ℝ≥0∞ := eLpNorm (ℓ.meet U ps) q (timeMeasure J)

variable {U}

theorem slice_le_meet {ps : List ℝ≥0∞} {p : ℝ≥0∞} (hp : p ∈ ps) (s : J) :
    ℓ.slice p U s ≤ ℓ.meet U ps s :=
  List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem hp)

/-- Every mixed norm of the list is bounded by the norm of the intersection. -/
theorem mixed_le_meet (q : ℝ≥0∞) {ps : List ℝ≥0∞} {p : ℝ≥0∞} (hp : p ∈ ps) :
    ℓ.mixed q p U ≤ ℓ.mixedMeet U q ps :=
  eLpNorm_mono_enorm fun s => ℓ.slice_le_meet hp s

theorem mixedMeet_single (q p : ℝ≥0∞) : ℓ.mixedMeet U q [p] = ℓ.mixed q p U :=
  congrArg (eLpNorm · q (timeMeasure J)) (funext fun _ => List.sum_singleton)

end Leaves

/-! ### Weak classes on a leaf -/

/-- The class `W^{1,p}_loc` in the coordinate `x`. The scalar `w` has the distributional
derivatives `D`, and both are locally `p`-integrable for `dx`. For `p = 1` this is the class of
locally weakly differentiable scalars. -/
structure LocalClass (p : ℝ≥0∞) (w : X → ℝ) (D : X → X) : Prop where
  weak : HasWeakGradient ⊤ w D
  value : ∀ K : Set X, IsCompact K → MemLp w p (volume.restrict K)
  gradient : ∀ K : Set X, IsCompact K → MemLp D p (volume.restrict K)

/-- The length of `dw = ∑ D_i dx^i` in the dual of the leaf metric. -/
def gradientLength (b : BilinearField 𝓘(ℝ,X) X) (D : X → X) : X → ℝ :=
  covectorLength b fun x => (innerSL ℝ (D x) : X →L[ℝ] ℝ)

section Leaf

variable {b : BilinearField 𝓘(ℝ,X) X} (hb : IsRiemannian 𝓘(ℝ,X) b)

/-- The two scalar Sobolev premises on a leaf, with the constants `K = C_S` and `K₆ = C_{S,6}`. -/
structure WeakSobolev (K K₆ : ℝ) : Prop where
  embedding : ∀ w D, LocalClass 1 w D →
    MemLp w 2 (volumeMeasure hb) ∨ MemLp w 6 (volumeMeasure hb) →
    MemLp (gradientLength b D) 2 (volumeMeasure hb) →
    eLpNorm w 6 (volumeMeasure hb) ≤
      ENNReal.ofReal K * eLpNorm (gradientLength b D) 2 (volumeMeasure hb)
  bounded : ∀ w D, LocalClass 1 w D → MemLp w 6 (volumeMeasure hb) →
    MemLp (gradientLength b D) 6 (volumeMeasure hb) →
    eLpNorm w ⊤ (volumeMeasure hb) ≤ ENNReal.ofReal K₆ *
      (eLpNorm w 6 (volumeMeasure hb) + eLpNorm (gradientLength b D) 6 (volumeMeasure hb))

theorem gradientLength_smooth (u : X → ℝ) :
    gradientLength b (_root_.gradient u) = covectorLength b (mvfderiv 𝓘(ℝ,X) u) := by
  refine congrArg (covectorLength b) (funext fun x => ?_)
  refine Eq.trans ?_ (mfderiv_eq_fderiv (𝕜 := ℝ) (f := u) (x := x)).symm
  exact (InnerProductSpace.toDual ℝ X).apply_symm_apply (fderiv ℝ u x)

/-- Continuous functions are integrable to every power on compact sets. -/
theorem compact_memLp {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F] {f : X → F}
    (hf : Continuous f) (p : ℝ≥0∞) {K : Set X} (hK : IsCompact K) :
    MemLp f p (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable c
    ((ae_restrict_iff' hK.measurableSet).mpr (.of_forall hc))

/-- Smooth functions belong to every class. -/
theorem localClass_smooth {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (p : ℝ≥0∞) :
    LocalClass p u (_root_.gradient u) := by
  have hg : Continuous (_root_.gradient u) :=
    (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hu.continuous_fderiv (by simp))
  refine ⟨⟨hu.continuous.locallyIntegrable.locallyIntegrableOn _,fun i => ?_⟩,
    fun _ => compact_memLp hu.continuous p,fun _ => compact_memLp hg p⟩
  have h := Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume) (Ω := ⊤)
    (hu.of_le (by simp)).contDiffOn (EuclideanSpace.single i (1:ℝ))
  have he (x : X) : _root_.gradient u x i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
    rw [_root_.gradient,← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ),
      EuclideanSpace.inner_single_right]
    simp
  exact h.congr .rfl (.of_forall fun x => (he x).symm)

variable {hb}

/-- The premises for smooth functions. -/
theorem WeakSobolev.smooth {K K₆ : ℝ} (h : WeakSobolev hb K K₆) {u : X → ℝ}
    (hu : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u) :
    (MemLp u 2 (volumeMeasure hb) ∨ MemLp u 6 (volumeMeasure hb) →
      MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 2 (volumeMeasure hb) →
      eLpNorm u 6 (volumeMeasure hb) ≤ ENNReal.ofReal K * slope hb 2 u) ∧
    (MemLp u 6 (volumeMeasure hb) →
      MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 6 (volumeMeasure hb) →
      eLpNorm u ⊤ (volumeMeasure hb) ≤
        ENNReal.ofReal K₆ * (eLpNorm u 6 (volumeMeasure hb) + slope hb 6 u)) := by
  have hc := localClass_smooth hu.contDiff 1
  rw [slope,slope,← gradientLength_smooth]
  exact ⟨h.embedding u _ hc,h.bounded u _ hc⟩

end Leaf

/-! ### Framed products -/

section Product

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

section Express

variable {C : Setting I g t} {Ω : Set Event} (P : ProductChart C Ω) {f : M → ℝ}

open Classical in
/-- A function on the slab as a function of the coordinates, extended by zero. -/
def express (f : M → ℝ) (z : Event) : ℝ :=
  if h : ∃ p, P.map p = z then f h.choose else 0

theorem express_map (p : M) : express P f (P.map p) = f p := by
  have h : ∃ q, P.map q = P.map p := ⟨p,rfl⟩
  rw [express,dif_pos h,P.embedding.injective h.choose_spec]

/-- Every smooth function on the slab has smooth extensions in the coordinates, also at the caps. -/
theorem express_smooth (hf : SmoothScalar I f) : Bel.ChartSmooth Ω (express P f) := by
  intro z hz
  obtain ⟨p,rfl⟩ := P.exists_point hz
  have hs := mem_extChartAt_source (I := I) p
  obtain ⟨φ,U,hU,hpU,hφ,he,hi⟩ := P.chart_extension p p hs
  obtain ⟨τ,D,hD⟩ := hf p p hs
  obtain ⟨e,rfl,hpe,heU,-,hψ⟩ := Optical.Ordinary.local_inverse hφ
    (hU.interior_eq.symm ▸ hpU) hi.bijective
  have hz₀ : e (extChartAt I p p) = P.map p := (he p hs hpU).1
  have hN : {q | q ∈ (extChartAt I p).source ∧ extChartAt I p q ∈ e.source ∩ D} ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds (I := I) p) ((continuousAt_extChartAt (I := I)
      p).preimage_mem_nhds ((e.open_source.inter hD.isOpen).mem_nhds ⟨hpe,hD.mem⟩))
  rw [P.embedding.nhds_eq_comap,mem_comap] at hN
  obtain ⟨V,hV,hVs⟩ := hN
  obtain ⟨W,hW,ho,hpW⟩ := mem_nhds_iff.mp hV
  refine ⟨τ ∘ e.symm,(e.target ∩ e.symm ⁻¹' D) ∩ W,
    (e.symm.isOpen_inter_preimage hD.isOpen).inter ho,⟨⟨?_,?_⟩,hpW⟩,
    hD.smooth.comp (hψ.mono fun y hy => hy.1.1) fun y hy => hy.1.2,?_⟩
  · rw [← hz₀]
    exact e.map_source hpe
  · rw [mem_preimage,← hz₀,e.left_inv hpe]
    exact hD.mem
  · rintro z ⟨hz',-,hzW⟩
    obtain ⟨q,rfl⟩ := P.exists_point hz'
    obtain ⟨hq,hqe,hqD⟩ := hVs (hW hzW)
    have h := (he q hq (heU hqe)).1
    rw [Function.comp_apply,← h,e.left_inv hqe,h,express_map,hD.agrees q hq hqD]

end Express

/-- The definition `st:fd176-1:product` over the interval `[a,b]` with the constant `Λ`. -/
structure FramedProduct (C : Setting I g t) (a b Λ : ℝ) where
  lt : a < b
  width : b - a ≤ 1
  chart : ProductChart C (Icc a b ×ˢ univ)
  slab : FramedSlab C (Time.Domain.closedInterval lt).toInterval (fun _ => X)
    fun s => chart.slice fun x => ⟨s.property,mem_univ x⟩
  lapse_range : ∀ p, lapse I g t p ∈ Icc (1/2) 1
  one_le : 1 ≤ Λ
  comparable : ∀ s ∈ Icc a b, ∀ x v : X,
    Λ⁻¹ * ‖v‖ ^ 2 ≤ chart.h (s,x) v v ∧ chart.h (s,x) v v ≤ Λ * ‖v‖ ^ 2

namespace FramedProduct

variable {C : Setting I g t} {a b Λ : ℝ} (P : FramedProduct C a b Λ)

/-- The time interval `[a,b]`. -/
abbrev J : Time.Interval := (Time.Domain.closedInterval P.lt).toInterval

/-- The leaf at the time `s` in the coordinate `x`. -/
abbrev leaf (s : P.J) : X → M := P.chart.slice fun x => ⟨s.property,mem_univ x⟩

theorem long : Long P.J := (Time.Domain.closedInterval P.lt).proper

/-- The coordinate field `∂_t` is `n T`, and the leaf metric is the coefficient of the chart. -/
theorem coordinates (p : M) :
    (P.chart.pull (fun _ => ((1:ℝ),(0:X))) p = lapse I g t p • C.e 0 p) ∧
    lapse I g t p = P.chart.n (P.chart.map p) ∧
    ∀ s : P.J, inducedField 𝓘(ℝ,X) I (P.leaf s) g = fun x => P.chart.h (s.val,x) := by
  refine ⟨?_,P.chart.lapse_eq p,fun s => P.chart.slice_metric _⟩
  refine P.chart.dι_injective p ?_
  rw [P.chart.dι_pull,map_smul,P.chart.normal_eq,P.chart.lapse_eq]
  have hn := (P.chart.n_pos (P.chart.mem p)).ne'
  exact Prod.ext (mul_inv_cancel₀ hn).symm (smul_zero _).symm

/-- The scalar Sobolev premises on every leaf, with constants at least one. -/
structure Premises (K K₆ : ℝ) : Prop where
  one_le : 1 ≤ K
  one_le_six : 1 ≤ K₆
  leaf : ∀ s : P.J, WeakSobolev (C.spatial (P.slab.level s)) K K₆

end FramedProduct

end Product

end Curvature.Recovery
