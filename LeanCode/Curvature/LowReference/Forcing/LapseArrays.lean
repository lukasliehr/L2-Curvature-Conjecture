import Curvature.LowReference.LowBounds
import Curvature.Recovery.ArrayDual.Measures
import Curvature.Recovery.Budgets.WordClasses
import Curvature.Recovery.Entry.Basic
import Curvature.Recovery.Remainder.Entries
import Curvature.Recovery.TimeWord.Identities

/-!
# Arrays and norms on the framed product of the collar data

For Lemma `st:fd179-1:lapse`. The framed product of the data of `st:fm180-5:jet-data` has the leaves
`{t} × ℝ³` and the leaf measures of the coordinates `(t,x)`. The restriction of an array of smooth
functions of `(t,x)` has the same slice norms, mixed norms and spacetime norm, and its frame
derivatives and its image under `□` and `Δ + a_i e_i` are the restrictions of those in the
coordinates. A triple of matrices with one index raised whose lowered entries are skew is described
by its independent lowered entries, and every norm of the full array is `√2` times the norm of the
independent entries, also after differentiation.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.LowReference.JetData

open Aggregation.CapInputs (hilbertMetric hilbertModel hilbert_lapse model_etale)
open Bel (ChartPoint)
open Connection (Mat Skew lower)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open Optical.Lapse (Fields Framed slab)
open Optical.Lapse.Framed (incl_slab len)
open Optical.NormalizedPhase.Interval
open Recovery (Leaves matrices upper words)
open Recovery.Budgets (hilbert_frame)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₂" => hilbertModel

variable {S Λ : ℝ} (D : JetData S Λ) {κ κ' ι : Type*}

/-- The array on the product whose entries are the restrictions of functions of `(t,x)`. -/
def pulled (U : κ → ChartPoint → ℝ) (p : D.times × X) (b : κ) : ℝ := U b (incl p)

/-! ### The leaves and the norms -/

section Norms

theorem product_leaf (s : D.framedProduct.J) (x : X) : D.framedProduct.leaf s x = (s,x) :=
  D.framedProduct.chart.embedding.injective (D.framedProduct.chart.map_slice _ _)

private theorem volume_congr {b b' : BilinearField 𝓘(ℝ,X) X} (hb : IsRiemannian 𝓘(ℝ,X) b)
    (hb' : IsRiemannian 𝓘(ℝ,X) b') (h : b = b') : volumeMeasure hb = volumeMeasure hb' := by
  subst h
  rfl

/-- The volume of a leaf is the leaf measure in the coordinates. -/
theorem product_measure (s : D.framedProduct.J) :
    D.framedProduct.slab.leaves.measure s = D.toFramed.leaf s.val :=
  (volume_congr (D.euclidean.spatial (D.framedProduct.slab.level s))
    (D.toFramed.leaf_riemannian s.property)
    ((D.framedProduct.coordinates (D.framedProduct.leaf s 0)).2.2 s)).trans
      (D.toFramed.leaf_volume s.property).symm

/-- Lebesgue measure on the subtype of the times is the restriction to the interval. -/
private theorem time_norm (f : ℝ → ℝ≥0∞) (q : ℝ≥0∞) :
    eLpNorm (fun s : Icc 0 S => f s.val) q (volume.comap Subtype.val) =
      eLpNorm f q (volume.restrict (Icc 0 S)) := by
  rw [← map_comap_subtype_coe measurableSet_Icc]
  exact ((MeasurableEmbedding.subtype_coe measurableSet_Icc).eLpNorm_map_measure).symm

variable [Fintype κ] [Fintype κ'] (U : κ → ChartPoint → ℝ)

theorem pulled_length (p : D.times × X) : arrayNorm (D.pulled U p) = len U (incl p) := rfl

theorem slice_pulled (p : ℝ≥0∞) (s : D.framedProduct.J) :
    D.framedProduct.slab.leaves.slice p (D.pulled U) s = D.toFramed.leafSize s.val p U := by
  rw [Leaves.slice,D.product_measure]
  exact congrArg (eLpNorm · p (D.toFramed.leaf s.val)) (funext fun x =>
    congrArg (fun q => arrayNorm (D.pulled U q)) (D.product_leaf s x))

theorem mixed_pulled (q p : ℝ≥0∞) :
    D.framedProduct.slab.leaves.mixed q p (D.pulled U) = D.toFramed.mixed q p U :=
  (congrArg (fun f => eLpNorm f q (SliceMeasurable.timeMeasure D.framedProduct.J))
    (funext (D.slice_pulled U p))).trans (time_norm (fun t => D.toFramed.leafSize t p U) q)

/-- The metric and the lapse of the data satisfy the comparison of the leaf spaces. -/
theorem field_comparison : D.toFields.Comparison Λ where
  length := D.length
  smooth := D.smooth_g
  symmetric := D.symmetric
  positive := D.positive
  one := D.one
  smooth_n := D.smooth_n
  comparison := D.comparison
  lapse := D.lapse

theorem bulk_pulled {U : κ → ChartPoint → ℝ} (hU : ∀ b, ContDiffOn ℝ ∞ (U b) (slab S)) :
    D.framedProduct.slab.leaves.bulk (D.pulled U) = D.toFramed.bulk U := by
  have hb : Optical.Lapse.BorelArray S U := fun b =>
    (continuousOn_iff_continuous_restrict.mp (hU b).continuousOn).measurable
  have h := D.field_comparison.bulk_sq hb
  have he : ∫⁻ s, ∫⁻ x, ‖arrayNorm (D.pulled U (D.framedProduct.slab.leaves.map s x))‖ₑ ^ (2:ℝ) *
      ENNReal.ofReal (D.framedProduct.slab.leaves.lapse (D.framedProduct.slab.leaves.map s x))
        ∂D.framedProduct.slab.leaves.measure s ∂SliceMeasurable.timeMeasure D.framedProduct.J =
      D.toFramed.bulk U ^ 2 := by
    rw [h,← map_comap_subtype_coe measurableSet_Icc,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).lintegral_map]
    refine lintegral_congr fun s => ?_
    rw [D.product_measure]
    refine lintegral_congr fun x => ?_
    have hx : D.framedProduct.slab.leaves.map s x = (s,x) := D.product_leaf s x
    have hn : D.framedProduct.slab.leaves.lapse (s,x) = D.n (s.val,x) :=
      hilbert_lapse D.slabMetric (s,x)
    refine (congrArg (fun q => ‖arrayNorm (D.pulled U q)‖ₑ ^ (2:ℝ) *
      ENNReal.ofReal (D.framedProduct.slab.leaves.lapse q)) hx).trans ?_
    exact (congrArg₂ (· * ·) (ENNReal.rpow_two _) (congrArg ENNReal.ofReal hn)).trans
      (mul_comm _ _)
  rw [Leaves.bulk,he,← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num

end Norms

/-! ### Frame derivatives -/

section Derivatives

variable {U : κ → ChartPoint → ℝ} (hU : ∀ b, ContDiffOn ℝ ∞ (U b) (slab S))

theorem restrict_scalar {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) :
    SmoothScalar A₂ (u ∘ incl : D.times × X → ℝ) := by
  have h : SmoothScalar A (u ∘ incl : D.times × X → ℝ) :=
    Framed.setting_smooth (B := D.toFramed) hu
  exact model_etale.scalar h

/-- The frame derivatives in the Euclidean model are those in the coordinates. -/
theorem restrict_derivative {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) (μ : Fin 4)
    (p : D.times × X) : Connection.D A₂ (D.euclidean.e μ) (u ∘ incl) p =
      fderivWithin ℝ u (slab S) (incl p) (D.e μ (incl p)) := by
  have h : SmoothScalar A (u ∘ incl : D.times × X → ℝ) :=
    Framed.setting_smooth (B := D.toFramed) hu
  exact (model_etale.D_map D.setting D.euclidean (hilbert_frame D.maximal) p
    h.mdifferentiable μ).trans (Framed.setting_D (hm := D.maximal) hu μ p)

theorem restrict_time {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) :
    D.euclidean.T (u ∘ incl) = D.dT u ∘ incl := funext fun p =>
  (D.restrict_derivative hu 0 p).trans
    (congrArg (fderivWithin ℝ u (slab S) (incl p)) (D.toFramed.e_zero (incl_slab p)))

/-- The operator `□` in the Euclidean model is the one in the coordinates. -/
theorem restrict_box {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) :
    D.euclidean.box (u ∘ incl) = D.toFramed.box u ∘ incl := funext fun p => by
  have h : SmoothScalar A (u ∘ incl : D.times × X → ℝ) :=
    Framed.setting_smooth (B := D.toFramed) hu
  exact (model_etale.box_map D.setting D.euclidean (hilbert_frame D.maximal) p h).trans
    (Framed.setting_box (hm := D.maximal) hu p)

/-- The operator `Δ + a_i e_i` in the Euclidean model is the one in the coordinates. -/
theorem restrict_spatial {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S))
    (p : D.times × X) : D.euclidean.lap (u ∘ incl) p + D.euclidean.dotA (u ∘ incl) p =
      D.toFramed.spatialWave u (incl p) := by
  have h := D.euclidean.wave_splitting (D.restrict_scalar hu) p
  rw [D.restrict_box hu,D.restrict_time hu,D.restrict_time (D.toFramed.dT_smooth hu)] at h
  change -D.dT (D.dT u) (incl p) + D.toFramed.spatialWave u (incl p) = _ at h
  change _ = -D.dT (D.dT u) (incl p) + _ + _ at h
  linarith

include hU

theorem grad_pulled : Recovery.grad D.euclidean (D.pulled U) = D.pulled (D.toFramed.d U) :=
  funext fun p => funext fun a => D.restrict_derivative (hU a.2) a.1.succ p

theorem full_pulled : Recovery.full D.euclidean (D.pulled U) = D.pulled (D.toFramed.full U) :=
  funext fun p => funext fun a => D.restrict_derivative (hU a.2) a.1 p

theorem time_pulled : Recovery.time D.euclidean (D.pulled U) = D.pulled (D.toFramed.dt U) :=
  funext fun p => funext fun b => congrFun (D.restrict_time (hU b)) p

theorem jet_two_pulled [Fintype κ] (p : D.times × X) :
    arrayNorm (Recovery.jet D.euclidean 2 (D.pulled U) p) =
      len (D.toFramed.d (D.toFramed.d U)) (incl p) := by
  rw [Recovery.jet_two,D.grad_pulled hU,D.grad_pulled (D.toFramed.d_smooth hU)]
  rfl

end Derivatives

/-! ### Skew matrices with one index raised -/

/-- The matrices `V` have skew lowered entries, and those above the diagonal are the restrictions of
the smooth functions `U` of `(t,x)`. -/
structure Lowered (V : ι → D.times × X → Mat) (U : ι × Pair → ChartPoint → ℝ) : Prop where
  skew : ∀ i p, Skew (V i p)
  smooth : ∀ a, ContDiffOn ℝ ∞ (U a) (slab S)
  entry : upper V = D.pulled U

/-- The length of the array `W` is `√2` times the length of the restriction of `U`. -/
def Doubled (W : D.times × X → κ → ℝ) (U : κ' → ChartPoint → ℝ) [Fintype κ] [Fintype κ'] : Prop :=
  ∀ p, arrayNorm (W p) = √2 * arrayNorm (D.pulled U p)

variable {D}

namespace Doubled

variable [Fintype κ] [Fintype κ'] {W : D.times × X → κ → ℝ} {U : κ' → ChartPoint → ℝ}

theorem slice (h : D.Doubled W U) (p : ℝ≥0∞) (s : D.framedProduct.J) :
    D.framedProduct.slab.leaves.slice p W s =
      ENNReal.ofReal √2 * D.toFramed.leafSize s.val p U := by
  rw [← D.slice_pulled]
  exact (D.framedProduct.slab.leaves.scale (Real.sqrt_nonneg 2) h).1 p s

theorem mixed (h : D.Doubled W U) (q p : ℝ≥0∞) :
    D.framedProduct.slab.leaves.mixed q p W = ENNReal.ofReal √2 * D.toFramed.mixed q p U := by
  rw [← D.mixed_pulled]
  exact (D.framedProduct.slab.leaves.scale (Real.sqrt_nonneg 2) h).2.2.1 q p

theorem bulk (h : D.Doubled W U) (hU : ∀ b, ContDiffOn ℝ ∞ (U b) (slab S)) :
    D.framedProduct.slab.leaves.bulk W = ENNReal.ofReal √2 * D.toFramed.bulk U := by
  rw [← D.bulk_pulled hU]
  exact (D.framedProduct.slab.leaves.scale (Real.sqrt_nonneg 2) h).2.2.2.1

end Doubled

namespace Lowered

variable {V : ι → D.times × X → Mat} {U : ι × Pair → ChartPoint → ℝ} (h : D.Lowered V U)
include h

private theorem of_words [Fintype ι] {β : Type*} [Fintype β] (W : β → List (Fin 4))
    (p : D.times × X) : arrayNorm (words D.euclidean W (matrices V) p) =
      √2 * arrayNorm (words D.euclidean W (D.pulled U) p) := by
  have hs := Recovery.words_upper D.euclidean W h.skew p
  rw [h.entry] at hs
  refine (sq_eq_sq₀ (DivCurl.arrayNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (DivCurl.arrayNorm_nonneg _))).mp ?_
  rw [hs,mul_pow,Real.sq_sqrt zero_le_two]

theorem value [Fintype ι] : D.Doubled (matrices V) U := fun p => by
  have hs := Recovery.matrices_upper h.skew p
  rw [h.entry] at hs
  refine (sq_eq_sq₀ (DivCurl.arrayNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (DivCurl.arrayNorm_nonneg _))).mp ?_
  rw [hs,mul_pow,Real.sq_sqrt zero_le_two]

theorem gradient [Fintype ι] :
    D.Doubled (Recovery.grad D.euclidean (matrices V)) (D.toFramed.d U) := fun p => by
  rw [← D.grad_pulled h.smooth]
  exact h.of_words _ p

theorem full [Fintype ι] :
    D.Doubled (Recovery.full D.euclidean (matrices V)) (D.toFramed.full U) := fun p => by
  rw [← D.full_pulled h.smooth]
  exact h.of_words _ p

theorem second [Fintype ι] :
    D.Doubled (Recovery.jet D.euclidean 2 (matrices V)) (D.toFramed.d (D.toFramed.d U)) :=
  fun p => (h.of_words _ p).trans (congrArg (√2 * ·) (D.jet_two_pulled h.smooth p))

/-- An odd operator that acts on the entries preserves the relation. -/
private theorem operated {𝓓 : (D.times × X → ℝ) → D.times × X → ℝ}
    (hs : ∀ f, SmoothScalar A₂ f → ∀ p, 𝓓 (fun q => -f q) p = -𝓓 f p)
    {𝓔 : (ChartPoint → ℝ) → ChartPoint → ℝ}
    (hd : ∀ u, ContDiffOn ℝ ∞ u (slab S) → ContDiffOn ℝ ∞ (𝓔 u) (slab S))
    (he : ∀ u, ContDiffOn ℝ ∞ u (slab S) → 𝓓 (u ∘ incl) = 𝓔 u ∘ incl)
    (hV : ∀ i α β, SmoothScalar A₂ fun p => V i p α β) :
    D.Lowered (fun i p => Matrix.of fun α β => 𝓓 (fun q => V i q α β) p) (fun a => 𝓔 (U a)) := by
  have hc (i : ι) (α β : Fin 4) (p : D.times × X) :
      Connection.sign α * 𝓓 (fun q => V i q α β) p =
        𝓓 (fun q => Connection.sign α * V i q α β) p := by
    refine Fin.cases ?_ (fun j => ?_) α
    · rw [Connection.sign_zero,neg_one_mul,← hs _ (hV i 0 β)]
      exact congrArg (fun f => 𝓓 f p) (funext fun q => (neg_one_mul _).symm)
    · rw [Connection.sign_succ,one_mul]
      exact congrArg (fun f => 𝓓 f p) (funext fun q => (one_mul _).symm)
  have hw (i : ι) (α β : Fin 4) : SmoothScalar A₂ fun q => lower (V i q) α β :=
    (SmoothScalar.constant (Connection.sign α)).mul (hV i α β)
  refine ⟨fun i p α β => ?_,fun a => hd _ (h.smooth a),funext fun p => funext fun a => ?_⟩
  · refine (hc i α β p).trans (Eq.trans ?_ (congrArg Neg.neg (hc i β α p)).symm)
    refine Eq.trans ?_ (hs _ (hw i β α) p)
    exact congrArg (fun f => 𝓓 f p) (funext fun q => h.skew i q α β)
  · refine (hc a.1 _ _ p).trans ?_
    have hu : (fun q => lower (V a.1 q) a.2.val.1 a.2.val.2) = U a ∘ incl :=
      funext fun q => congrFun (congrFun h.entry q) a
    exact (congrArg (fun f => 𝓓 f p) hu).trans (congrFun (he _ (h.smooth a)) p)

variable (hV : ∀ i α β, SmoothScalar A₂ fun p => V i p α β)
include hV

/-- The normal derivative of the matrices. -/
theorem rate : D.Lowered (fun i p => Matrix.of fun α β => D.euclidean.T (fun q => V i q α β) p)
    (D.toFramed.dt U) :=
  h.operated (𝓓 := D.euclidean.T) (𝓔 := D.dT) (fun f _ p => congrFun (D.euclidean.T_neg f) p)
    (fun _ hu => D.toFramed.dT_smooth hu) (fun _ hu => D.restrict_time hu) hV

/-- The operator `□` on the entries of the matrices. -/
theorem wave : D.Lowered (fun i p => Matrix.of fun α β => D.euclidean.box (fun q => V i q α β) p)
    (fun a => D.toFramed.box (U a)) :=
  h.operated (𝓓 := D.euclidean.box) (𝓔 := D.toFramed.box)
    (fun _ hf p => Recovery.Generating.box_neg D.euclidean hf p)
    (fun _ hu => Framed.box_smooth D.toFramed hu) (fun _ hu => D.restrict_box hu) hV

/-- The operator `Δ + a_i e_i` on the entries of the matrices. -/
theorem spatial : D.Lowered (fun i p => Matrix.of fun α β =>
      D.euclidean.lap (fun q => V i q α β) p + D.euclidean.dotA (fun q => V i q α β) p)
    (fun a => D.toFramed.spatialWave (U a)) := by
  refine h.operated (𝓓 := fun f p => D.euclidean.lap f p + D.euclidean.dotA f p)
    (𝓔 := D.toFramed.spatialWave) (fun f hf p => ?_)
    (fun _ hu => Framed.spatialWave_smooth D.toFramed hu)
    (fun _ hu => funext (D.restrict_spatial hu)) hV
  have hn : SmoothScalar A₂ fun q => -f q := by
    have h := (SmoothScalar.constant (-1)).mul hf
    exact (funext fun q => neg_one_mul (f q) : (fun q => -1 * f q) = fun q => -f q) ▸ h
  have h₁ := D.euclidean.wave_splitting hn p
  have h₂ := D.euclidean.wave_splitting hf p
  have h₃ := Recovery.Generating.box_neg D.euclidean hf p
  have h₄ : D.euclidean.T (D.euclidean.T fun q => -f q) p = -D.euclidean.T (D.euclidean.T f) p := by
    have e : D.euclidean.T (fun q => -f q) = -D.euclidean.T f := D.euclidean.T_neg f
    rw [e]
    exact congrFun (D.euclidean.T_neg _) p
  linarith

variable [Fintype ι]

theorem time_value : D.Doubled (Recovery.time D.euclidean (matrices V)) (D.toFramed.dt U) :=
  (h.rate hV).value

theorem time_gradient : D.Doubled (Recovery.grad D.euclidean (Recovery.time D.euclidean
    (matrices V))) (D.toFramed.d (D.toFramed.dt U)) := (h.rate hV).gradient

theorem wave_value : D.Doubled (Recovery.waveField D.euclidean (matrices V))
    (fun a => D.toFramed.box (U a)) := (h.wave hV).value

theorem wave_gradient : D.Doubled (Recovery.grad D.euclidean (Recovery.waveField D.euclidean
    (matrices V))) (D.toFramed.d fun a => D.toFramed.box (U a)) := (h.wave hV).gradient

end Lowered

end Curvature.LowReference.JetData
