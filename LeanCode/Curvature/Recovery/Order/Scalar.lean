import Curvature.Geometry.RegularSections
import Curvature.Green.LogLapse.Basic
import Curvature.Optical.ShortNull.Ambient
import Curvature.Recovery.Setting.Inputs
import Curvature.Recovery.Setting.Potential

/-!
# The normalized potential and the scalar estimates of a low slab

Definition `st:universal-order:setting` (1). The potential is normalized leaf by leaf, by its norms
and the equation `-ΔB = curl A` tested against compactly supported smooth functions. The scalar
estimates (LB2) concern functions with weak derivatives on one leaf. The gradient estimate has the
exponents 2 and 3 and allows two forms of a divergence, `div(∑ F_i e_i)` for `σ = 0` and `∑ e_i F_i`
for `σ = 1`. Its solutions always have a square integrable gradient.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Level Mat Setting)
open DivCurl (arrayNorm)
open Green (Covector WeakDifferential covectorLength pair)
open Harmonic (X laplacian volumeMeasure)
open LeafInverse (LeafEquation)
open Strategy (WeakPoisson pairing)

/-! ### Scalar estimates on a leaf -/

section Leaf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {b : BilinearField 𝓘(ℝ,X) N}
  (hb : IsRiemannian 𝓘(ℝ,X) b) (F : LeafInverse.Frame b)

/-- The scalar estimates (LB2) on a leaf with the constant `K`. The weak differential of `v` is
`q`, the exponent of `f` is `3p/(3+p)`, and `LeafEquation` with `σ = 0` or `σ = 1` is the equation
`Δv = f + div(∑ Y_i e_i)` or `Δv = f + ∑ e_i Y_i` in distributions. -/
structure ScalarBounds (K : ℝ) : Prop where
  sobolev : ∀ (v : N → ℝ) (q : Covector N), WeakDifferential hb univ v q →
    MemLp v 2 (volumeMeasure hb) ∨ MemLp v 6 (volumeMeasure hb) →
    MemLp (covectorLength b q) 2 (volumeMeasure hb) →
    eLpNorm v 6 (volumeMeasure hb) ≤
      ENNReal.ofReal K * eLpNorm (covectorLength b q) 2 (volumeMeasure hb)
  gradient : ∀ p r : ℝ≥0∞, p = 2 ∧ r = 6/5 ∨ p = 3 ∧ r = 3/2 → ∀ σ : ℝ, σ = 0 ∨ σ = 1 →
    ∀ (v : N → ℝ) (q : Covector N), WeakDifferential hb univ v q →
    MemLp v 6 (volumeMeasure hb) → MemLp (covectorLength b q) 2 (volumeMeasure hb) →
    ∀ (f : N → ℝ) (Y : N → X), MemLp f r (volumeMeasure hb) → MemLp Y p (volumeMeasure hb) →
    LeafEquation F hb σ q f Y →
    eLpNorm (covectorLength b q) p (volumeMeasure hb) ≤
      ENNReal.ofReal K * (eLpNorm f r (volumeMeasure hb) + eLpNorm Y p (volumeMeasure hb))
  second : SecondOrderInput hb F K (3/2)
  hessian : ∀ v : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ v →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) v)) 3 (volumeMeasure hb) →
    MemLp (laplacian hb v) 3 (volumeMeasure hb) →
    eLpNorm (fun x => hb.tensorNorm (Tensor.hessian Initial.basis hb.toSmoothMetric v x)) 3
        (volumeMeasure hb) ≤
      ENNReal.ofReal K * (eLpNorm (laplacian hb v) 3 (volumeMeasure hb) + slope hb 3 v)

/-- The frame components of a covector field as a vector in `ℝ³`. -/
def frameVector (q : Covector N) (x : N) : X := WithLp.toLp 2 fun i => F.component q i x

omit [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] in
include hb in
theorem frameVector_norm (q : Covector N) (x : N) :
    ‖frameVector F q x‖ = covectorLength b q x := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (LeafInverse.Frame.length_nonneg q x),
    EuclideanSpace.real_norm_sq_eq,F.length_sq hb]
  rfl

/-- The components of a covector field with measurable chart entries are measurable. -/
theorem component_ae {q : Covector N} (h : ∀ χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ N, ∀ i,
    AEStronglyMeasurable (fun y => Green.entries χ q y i) (volume.restrict χ.target))
    (i : Fin 3) : AEStronglyMeasurable (F.component q i) (volumeMeasure hb) := by
  refine Weighted.Elliptic.measurable_of_charts hb fun χ hχ => ?_
  have hV : ContDiffOn ℝ 0 (Atlas.vectorCoords χ fun x => F.e x i) χ.target := by
    have hs := Atlas.vectorCoords_regularOn hχ (k := 0) (by simp) isOpen_univ
      (((Optical.ShortNull.contMDiff_field (F.smooth i)).of_le (by simp)).contMDiffOn (s := univ))
    rwa [preimage_univ,inter_univ] at hs
  have hm := Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ => (h χ hχ l).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (l : Fin 3)).continuous.comp_aestronglyMeasurable
      (hV.continuousOn.aestronglyMeasurable (μ := volume) χ.open_target.measurableSet))
  refine hm.congr ?_
  filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
  have hc := congrArg (fun T : X →L[ℝ] ℝ => T (Atlas.vectorCoords χ (fun x => F.e x i) (χ p)))
    (Green.chartCovector_eq χ q (χ p))
  refine Eq.trans ?_ (hc.symm.trans ?_)
  · simp only [sum_apply,smul_apply,smul_eq_mul]
    rfl
  · have hr (r : N) (h : r = p) (w : X) : (q r : X →L[ℝ] ℝ) w = (q p : X →L[ℝ] ℝ) w := by
      subst h
      rfl
    refine (hr _ (χ.left_inv hp) _).trans ?_
    rw [Atlas.vectorCoords_apply hχ hp]
    exact (congrArg (q p) ((Atlas.differential hχ hp).symm_apply_apply (F.e p i))).trans
      (congrArg (fun r => q r (F.e r i)) (χ.left_inv hp)).symm

/-- The energy compatibility at the exponent 3. If `v` has a square integrable gradient, then the
distribution `Δv` belongs to the input space of the exponent 2, with the representation
`0 + div(∇v)`. The field `∇v` is given by its frame components. -/
theorem energy_representation {v : N → ℝ} {q : Covector N} (hq : WeakDifferential hb univ v q)
    (h₂ : MemLp (covectorLength b q) 2 (volumeMeasure hb)) :
    MemLp (0 : N → ℝ) (6/5) (volumeMeasure hb) ∧ MemLp (frameVector F q) 2 (volumeMeasure hb) ∧
      eLpNorm (frameVector F q) 2 (volumeMeasure hb) =
        eLpNorm (covectorLength b q) 2 (volumeMeasure hb) ∧
      LeafEquation F hb 0 q 0 (frameVector F q) := by
  have hn (x : N) : ‖frameVector F q x‖ = ‖covectorLength b q x‖ :=
    (frameVector_norm hb F q x).trans
      (Real.norm_of_nonneg (LeafInverse.Frame.length_nonneg q x)).symm
  have hm : AEStronglyMeasurable (frameVector F q) (volumeMeasure hb) :=
    (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable (aemeasurable_pi_iff.mpr fun i =>
      (component_ae hb F (fun χ hχ => hq.differential.measurable χ hχ (subset_univ _))
        i).aemeasurable).aestronglyMeasurable
  refine ⟨MemLp.zero,h₂.mono hm (.of_forall fun x => (hn x).le),
    eLpNorm_congr_norm_ae (.of_forall hn),fun φ _ => ?_⟩
  · simp only [Pi.zero_apply,zero_mul,sub_zero,integral_zero,neg_zero,zero_add]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact LeafHessian.pair_component F hb q (mvfderiv 𝓘(ℝ,X) φ) x

end Leaf

/-! ### The normalized potential -/

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j)

namespace FramedSlab

/-- The leafwise normalization `B ∈ L⁶`, `dB ∈ L²` and `-ΔB = curl A` of the potential, entry by
entry in distributions on every leaf. -/
def Normalized (B : Cartan.Potential I M) : Prop := ∀ (i : Fin 3) (α β : Fin 4) (s : J),
  WeakPoisson (C.spatial (h.level s))
    (pairing (C.spatial (h.level s)) fun x => curlA C i (j s x) α β) fun x => B.B i (j s x) α β

variable {h} {B : Cartan.Potential I M}

/-- The potential of the setting `st:remainder-flux:setting` is normalized. -/
theorem IsPotential.normalized (hB : h.IsPotential B) : h.Normalized B :=
  fun i α β s => (hB i α β s).solution

variable [∀ s, T2Space (P s)]

/-- For a normalized potential the equation holds at every point. -/
theorem normalized_iff : h.Normalized B ↔ ∀ (i : Fin 3) (α β : Fin 4) (s : J),
    MemLp (fun x => B.B i (j s x) α β) 6 (volumeMeasure (C.spatial (h.level s))) ∧
    MemLp (covectorLength (inducedField 𝓘(ℝ,X) I (j s) g)
      (mvfderiv 𝓘(ℝ,X) fun x => B.B i (j s x) α β)) 2 (volumeMeasure (C.spatial (h.level s))) ∧
    ∀ x, -C.lap (fun p => B.B i p α β) (j s x) = curlA C i (j s x) α β := by
  refine forall_congr' fun i => forall_congr' fun α => forall_congr' fun β => forall_congr'
    fun s => ?_
  refine (weakPoisson_pointwise _ (h.leaf_smooth (B.smooth i α β) s)
    (h.leaf_smooth (curlA_smooth C i α β) s).continuous).trans ?_
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x => ?_
  rw [laplacian_restrict C (h.level s) (B.smooth i α β)]

end FramedSlab

end Slab

end Curvature.Recovery
