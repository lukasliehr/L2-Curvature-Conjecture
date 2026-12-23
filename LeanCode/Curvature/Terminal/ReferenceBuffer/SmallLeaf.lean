import Curvature.Introduction.Development.CoreBalls.Ratio
import Curvature.Reduction.SmallData.Isometry
import Curvature.Strategy.Datum
import Curvature.Terminal.Entry.Result
import Curvature.Terminal.FramedProducts
import Curvature.Terminal.PreparedDatum

/-!
# The condition (S2) on the initial leaf

Step 4 of the proof of Theorem `st:a20-reference-buffer:main`. The physical metric lies between
`e/2` and `2e`, so in the chart `x ↦ x - y` the ball volume lemma with `m = 1/√2`, `M = √2` gives
`μ(B(y,s)) ≥ (π/6) s³ ≥ s³/2` for `0 < s ≤ 1`. The three tensor sizes are at most `C_D d`. The
labels of the initial leaf are an isometry of the data, which preserves all conditions of (S2).
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Harmonic (X)
open Initial.Annulus (Parameters)
open Reduction (SmallData)
open Restart.GraphSlab (interval)
open Strategy.NormalGraph (SpaceData)
open Temporal (Leaf)

local notation "S₃" => 𝓘(ℝ,X)

/-- The unit volume radius of a complete metric between `e/2` and `2e` is at least `1/2`. -/
theorem comparable_radius [MeasurableSpace X] [BorelSpace X] {g : BilinearField 𝓘(ℝ,X) X}
    (hg : IsRiemannian 𝓘(ℝ,X) g) (hl : hg.LengthComplete) (h : MetricWeights.Comparable g 2) :
    ENNReal.ofReal (1/2) ≤ volumeRadius hg 1 := by
  rw [volumeRadius.ofReal_le_iff hg (by norm_num)]
  intro x r hr
  have h₀ : (0:ℝ) < √2 := by positivity
  have h₂ : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₁ : (√2)⁻¹ ^ 2 = 2⁻¹ := by rw [inv_pow,h₂]
  have hm : (√2)⁻¹ ≤ √2 := by
    refine (sq_le_sq₀ (by positivity) h₀.le).mp ?_
    rw [h₁,h₂]
    norm_num
  have hc (y : X) : Atlas.coefficients (OpenPartialHomeomorph.refl X) g y = g y :=
    congrFun (Temporal.Interior.coefficients_refl g) y
  have key := volumeRadius.translated_lower hg hl (χ := OpenPartialHomeomorph.refl X) (x := x)
    (d := 2) (m := (√2)⁻¹) (A := √2)
    (IsManifold.subset_maximalAtlas (mem_singleton _)) (mem_univ x) two_pos (by positivity) hm
    (fun y _ => ⟨mem_univ _,fun v => by
      rw [hc,h₁,h₂]
      exact h _ v⟩) hr
  refine (volumeRadius.ratio_iff hg hl x hr.1 _).mp (le_trans ?_ key)
  have h₃ : (√2)⁻¹ / √2 = 1/2 := by
    rw [div_eq_iff h₀.ne',inv_eq_iff_eq_inv]
    field_simp
    exact h₂
  have h₄ : min 1 ((√2)⁻¹ * 2) = 1 := by
    refine min_eq_left ?_
    rw [inv_mul_eq_div,le_div_iff₀ h₀,one_mul]
    nlinarith [Real.sqrt_nonneg 2]
  rw [h₃,h₄]
  have := Real.pi_gt_three
  norm_num
  linarith

/-- The `L²` norm of a tensor on `ℝ³` only depends on the Borel sets. -/
theorem tensorL2_borel {g : BilinearField 𝓘(ℝ,X) X} (hg : IsRiemannian 𝓘(ℝ,X) g) {q : ℕ}
    (T : Tensor.Field X X 0 q) :
    (letI : MeasurableSpace X := borel X
     haveI : BorelSpace X := ⟨rfl⟩
     hg.tensorL2 T) = hg.tensorL2 T := by
  have key : ∀ (m : MeasurableSpace X) (h : BorelSpace X), m = borel X →
      (letI : MeasurableSpace X := borel X
       haveI : BorelSpace X := ⟨rfl⟩
       hg.tensorL2 T) = (letI := m; haveI := h; hg.tensorL2 T) := by
    rintro _ _ rfl
    rfl
  exact key _ inferInstance BorelSpace.measurable_eq

/-- The bound of the Ricci norm on `ℝ³` only depends on the Borel sets. -/
theorem ricci_borel {g : BilinearField 𝓘(ℝ,X) X} (hg : IsRiemannian 𝓘(ℝ,X) g) {K : ℝ}
    (h : Coulomb.IsRicci hg K) :
    letI : MeasurableSpace X := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    Coulomb.IsRicci hg K := by
  have key : ∀ (m : MeasurableSpace X) (h : BorelSpace X), m = borel X →
      (letI := m; haveI := h; Coulomb.IsRicci hg K) →
      (letI : MeasurableSpace X := borel X
       haveI : BorelSpace X := ⟨rfl⟩
       Coulomb.IsRicci hg K) := by
    rintro _ _ rfl h
    exact h
  exact key _ inferInstance BorelSpace.measurable_eq h

/-- The physical pair of a prepared input satisfies (S2) at every size `ε ∈ (0,1]` that bounds the
three tensor sizes. -/
theorem prepared_small {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : InputChoices p} (D : PreparedInput P) {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1)
    (h : D.space.metric.tensorL2 D.space.metric.curvatureTensor +
        D.space.metric.tensorL2 (Tensor.ofFormField D.second) +
        D.space.metric.tensorL2 (Tensor.covariantDerivative Initial.basis
          D.space.metric.toSmoothMetric (Tensor.ofFormField D.second)) ≤ ENNReal.ofReal ε) :
    SmallData D.space.datum ε := by
  refine SmallData.iff_borel.mpr ⟨D.coordinates.asymptoticallyFlat,hε.1,hε.2,?_,?_,?_⟩
  · exact (tensorL2_borel _ _).trans_le ((le_self_add.trans le_self_add).trans h)
  · refine (congrArg₂ (· + ·) (tensorL2_borel _ _) (tensorL2_borel _ _)).trans_le (le_trans ?_ h)
    rw [add_assoc]
    exact le_add_self
  · letI : MeasurableSpace X := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    exact (SmallData.radius_iff D.space.datum).mp
      (comparable_radius D.space.metric D.space.complete D.comparable)

section Leaf

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M] {a : ℝ} {ha : 0 < a}
    {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval ha, ChartedSpace X (Leaf (interval ha).toDomain t s)]
    [∀ s : interval ha, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha).toDomain t s)]
    {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    {d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F} (P : FramedDevelopment ha d)

/-- The initial leaf is connected, and it satisfies (S2) if the datum does. -/
theorem leaf_small : ∃ hc : ConnectedSpace (P.slab.Leaf P.slab.zero),
    ∀ {ε : ℝ}, SmallData H.datum ε → SmallData (P.slab.datum P.slab.zero hc) ε := by
  let e : X ≃ₘ^∞⟮S₃,S₃⟯ P.slab.Leaf P.slab.zero := d.initialMap
  have hc : ConnectedSpace (P.slab.Leaf P.slab.zero) :=
    e.surjective.connectedSpace e.continuous
  refine ⟨hc,fun h => ?_⟩
  obtain ⟨h₁,h₂⟩ := d.initial_pullback
  refine SmallData.of_isometry (D := P.slab.datum P.slab.zero hc) (D' := H.datum) e.symm ?_ ?_ h
  · exact (congrArg (inducedField S₃ S₃ e.symm) h₁.symm).trans (Entry.induced_symm e _)
  · exact (congrArg (inducedField S₃ S₃ e.symm) h₂.symm).trans (Entry.induced_symm e _)

end Leaf

end Curvature.Terminal.ReferenceBuffer
