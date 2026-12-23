import Curvature.LowReference.Forcing.LapseArrays
import Curvature.Optical.Lapse.Potential.Arrays
import Curvature.ProductSlab.Sources.LowLeaf
import Curvature.Recovery.Entry.Traces
import Curvature.Strategy.Framed.Estimates.LeafFrame

/-!
# The geometric fields on the framed product of the collar data

For Lemma `st:fd179-1:lapse`. The connection matrices of the framed product are described by the
independent lowered entries `(A_i)_{αβ}`, `(A₀)_{αβ}`, `α < β`. The curvature array has the length
of the array `R(e_α,e_β,e_γ,e_δ)`, and the acceleration, the second fundamental form, the lapse and
its normal derivative are the restrictions of those in the coordinates. The metric and the second
fundamental form of a leaf are those of the slice `{t} × ℝ³`, so that `D₀`, `‖k‖_{H¹}` and the norm
of the Hessian of a function are the ones in the coordinates.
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
open DivCurl (arrayNorm arrayNorm_reindex)
open Green.LogLapse (dK R)
open Harmonic (X volumeMeasure)
open Optical.Lapse (Fields Framed slab)
open Optical.Lapse.Framed (incl_slab len)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Recovery (accelerationField connectionField curvatureField lapseField matrices secondField
  single spatialField temporalField)
open Recovery.Budgets (hilbert_frame)
open ReferenceLapse (tensorH1)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₂" => hilbertModel
local notation "S₃" => 𝓘(ℝ,X)

variable {S Λ : ℝ} {D : JetData S Λ} {κ κ' κ'' : Type*} [Fintype κ] [Fintype κ'] [Fintype κ'']

/-! ### Bounds of the norms -/

section Bounds

variable {W : D.times × X → κ → ℝ} {U : κ' → ChartPoint → ℝ} {c : ℝ}

/-- A pointwise bound of the length passes to the norm on a leaf. -/
theorem slice_bound (hc : 0 ≤ c) (h : ∀ p, arrayNorm (W p) ≤ c * arrayNorm (D.pulled U p))
    (q : ℝ≥0∞) (s : D.framedProduct.J) : D.framedProduct.slab.leaves.slice q W s ≤
      ENNReal.ofReal c * D.toFramed.leafSize s.val q U := by
  rw [← D.slice_pulled,Recovery.Leaves.slice,Recovery.Leaves.slice,← Real.enorm_of_nonneg hc,
    ← eLpNorm_const_smul]
  exact eLpNorm_mono_real fun x =>
    (Real.norm_of_nonneg (DivCurl.arrayNorm_nonneg _)).trans_le (h _)

/-- An array with the length of the restriction of `U` has the same norms. -/
theorem slice_same (h : ∀ p, arrayNorm (W p) = arrayNorm (D.pulled U p)) (q : ℝ≥0∞)
    (s : D.framedProduct.J) :
    D.framedProduct.slab.leaves.slice q W s = D.toFramed.leafSize s.val q U :=
  (congrArg (fun f : D.times × X → ℝ => eLpNorm (fun x => f (D.framedProduct.leaf s x)) q
    (D.framedProduct.slab.leaves.measure s)) (funext h)).trans (D.slice_pulled U q s)

/-- The index of the independent entries can be changed by a bijection. -/
theorem Doubled.reindex {U : κ' → ChartPoint → ℝ} (e : κ'' ≃ κ')
    (h : D.Doubled W fun a => U (e a)) : D.Doubled W U := fun p =>
  (h p).trans (congrArg (√2 * ·) (arrayNorm_reindex e (D.pulled U p)))

end Bounds

/-! ### The connection and the curvature -/

section Connection

variable (D)

theorem spatial_lowered : D.Lowered D.euclidean.spatialA D.toFramed.pairs where
  skew _ p := D.euclidean.skew p _
  smooth := D.toFramed.pairs_smooth
  entry := funext fun p => funext fun a =>
    congrArg (fun M : Mat => lower M a.2.val.1 a.2.val.2) (D.euclidean_A a.1.succ p)

theorem temporal_lowered :
    D.Lowered (fun _ : Unit => D.euclidean.A 0) fun a => D.toFramed.pairs₀ a.2 where
  skew _ p := D.euclidean.skew p _
  smooth a := D.toFramed.pairs₀_smooth a.2
  entry := funext fun p => funext fun a =>
    congrArg (fun M : Mat => lower M a.2.val.1 a.2.val.2) (D.euclidean_A 0 p)

private theorem spatial_smooth (i : Fin 3) (α β : Fin 4) :
    SmoothScalar A₂ fun p => D.euclidean.spatialA i p α β := D.euclidean.smooth_A i.succ α β

private theorem temporal_smooth (_ : Unit) (α β : Fin 4) :
    SmoothScalar A₂ fun p => D.euclidean.A 0 p α β := D.euclidean.smooth_A 0 α β

theorem spatial_doubled : D.Doubled (spatialField D.euclidean) D.toFramed.pairs :=
  D.spatial_lowered.value

theorem spatial_full : D.Doubled (Recovery.full D.euclidean (spatialField D.euclidean))
    (D.toFramed.full D.toFramed.pairs) := D.spatial_lowered.full

theorem spatial_gradient : D.Doubled (Recovery.grad D.euclidean (spatialField D.euclidean))
    (D.toFramed.d D.toFramed.pairs) := D.spatial_lowered.gradient

theorem spatial_time : D.Doubled (Recovery.time D.euclidean (spatialField D.euclidean))
    (D.toFramed.dt D.toFramed.pairs) := D.spatial_lowered.time_value D.spatial_smooth

theorem temporal_doubled : D.Doubled (temporalField D.euclidean) D.toFramed.pairs₀ :=
  D.temporal_lowered.value.reindex (Equiv.punitProd Pair)

theorem temporal_gradient : D.Doubled (Recovery.grad D.euclidean (temporalField D.euclidean))
    (D.toFramed.d D.toFramed.pairs₀) :=
  D.temporal_lowered.gradient.reindex ((Equiv.refl _).prodCongr (Equiv.punitProd Pair))

theorem temporal_second : D.Doubled (Recovery.jet D.euclidean 2 (temporalField D.euclidean))
    (D.toFramed.d (D.toFramed.d D.toFramed.pairs₀)) :=
  D.temporal_lowered.second.reindex
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.punitProd Pair)))

theorem temporal_time : D.Doubled (Recovery.time D.euclidean (temporalField D.euclidean))
    (D.toFramed.dt D.toFramed.pairs₀) :=
  (D.temporal_lowered.time_value D.temporal_smooth).reindex (Equiv.punitProd Pair)

theorem temporal_time_gradient : D.Doubled (Recovery.grad D.euclidean
    (Recovery.time D.euclidean (temporalField D.euclidean)))
    (D.toFramed.d (D.toFramed.dt D.toFramed.pairs₀)) :=
  (D.temporal_lowered.time_gradient D.temporal_smooth).reindex
    ((Equiv.refl _).prodCongr (Equiv.punitProd Pair))

/-- The array of all four connection matrices is the pair of the arrays of `A₀` and `A`. -/
theorem connection_length (p : D.times × X) : arrayNorm (connectionField D.euclidean p) ≤
    arrayNorm (temporalField D.euclidean p) + arrayNorm (spatialField D.euclidean p) := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (DivCurl.arrayNorm_nonneg _)
    (DivCurl.arrayNorm_nonneg _),?_⟩
  have h : ∑ a, connectionField D.euclidean p a ^ 2 =
      arrayNorm (temporalField D.euclidean p) ^ 2 +
        arrayNorm (spatialField D.euclidean p) ^ 2 := by
    rw [DivCurl.arrayNorm_sq,DivCurl.arrayNorm_sq,Fintype.sum_prod_type,Fintype.sum_prod_type,
      Fintype.sum_prod_type,Fin.sum_univ_succ]
    exact congrArg (· + _) (Fintype.sum_unique fun u : Unit =>
      ∑ y, temporalField D.euclidean p (u,y) ^ 2).symm
  rw [h]
  nlinarith [DivCurl.arrayNorm_nonneg (temporalField D.euclidean p),
    DivCurl.arrayNorm_nonneg (spatialField D.euclidean p)]

/-- The curvature matrices have the length of the lowered curvature array. -/
theorem curvature_length (p : D.times × X) :
    arrayNorm (curvatureField D.euclidean p) = arrayNorm (D.pulled D.toFramed.R p) := by
  have h : curvatureField D.euclidean p = (fun a => D.toFramed.F a (incl p)) ∘
      Equiv.prodAssoc (Fin 4) (Fin 4) (Fin 4 × Fin 4) :=
    funext fun a => D.euclidean_F a.1.1 a.1.2 a.2.1 a.2.2 p
  rw [h,arrayNorm_reindex]
  exact D.toFramed.F_len (incl_slab p)

end Connection

/-! ### The acceleration, the second fundamental form and the lapse -/

section Lapse

variable (D)

theorem acceleration_pulled : accelerationField D.euclidean = D.pulled D.toFramed.a :=
  funext fun p => funext fun i =>
    (model_etale.a_map D.setting D.euclidean (hilbert_frame D.maximal) p i).trans
      (Framed.setting_a (hm := D.maximal) p i)

theorem euclidean_k (i j : Fin 3) (p : D.times × X) :
    D.euclidean.k i j p = D.toFramed.kk i j (incl p) :=
  (model_etale.k_map D.setting D.euclidean (hilbert_frame D.maximal) p i j).trans
    (Framed.setting_k (hm := D.maximal) p i j)

theorem second_pulled : secondField D.euclidean = D.pulled D.toFramed.secondArray :=
  funext fun p => funext fun a => D.euclidean_k a.1 a.2 p

theorem lapse_pulled : single (Curvature.lapse A₂ (hilbertMetric D.slabMetric)
    (cutClock D.times)) = D.pulled fun _ : Unit => D.n :=
  funext fun p => funext fun _ => hilbert_lapse D.slabMetric p

theorem lapseField_pulled :
    lapseField D.euclidean = D.pulled fun _ : Unit => D.dT D.n := by
  refine funext fun p => funext fun _ => ?_
  refine Eq.trans ?_ (congrFun (D.restrict_time D.toFramed.lapse_smooth) p)
  exact congrArg (fun f => D.euclidean.T f p) D.euclidean_lapse

/-- The gradient of a single function has the length of its three frame derivatives. -/
theorem gradient_unit (u : ChartPoint → ℝ) (p : D.times × X) :
    arrayNorm (D.pulled (D.toFramed.d fun _ : Unit => u) p) =
      arrayNorm (D.pulled (D.toFramed.ds u) p) :=
  arrayNorm_reindex (Equiv.prodPUnit (Fin 3)) (D.pulled (D.toFramed.ds u) p)

end Lapse

/-! ### The geometry of a leaf -/

section Leaf

variable (D) (s : D.framedProduct.J)

/-- The metric of a leaf in the coordinate `x`. -/
theorem product_metric : inducedField S₃ A₂ (D.framedProduct.leaf s) (hilbertMetric D.slabMetric) =
    D.leafMetric s.val := (D.framedProduct.coordinates (D.framedProduct.leaf s 0)).2.2 s

/-- The spatial frame of a leaf in the coordinate `x`. -/
theorem product_frame (x : X) (i : Fin 3) :
    (D.euclidean.leafFrame (D.framedProduct.slab.level s) x i : X) =
      ((D.toFramed.frameAt s.property x).val i : X) := by
  have hs (y : X) : (s.val,y) ∈ Icc 0 S ×ˢ (univ : Set X) := ⟨s.property,mem_univ y⟩
  have h₁ := D.framedProduct.chart.slice_deriv hs x (D.euclidean.leafE S₃ (D.framedProduct.leaf s)
    i x)
  have h₂ := D.euclidean.push_leafE (D.framedProduct.slab.level s) i x
  have h₃ := D.framedProduct.chart.frame_eq i (D.framedProduct.leaf s x)
  have h₄ := (h₁.symm.trans (congrArg _ h₂)).trans h₃
  have h₅ : D.framedProduct.chart.map (D.framedProduct.leaf s x) = (s.val,x) :=
    D.framedProduct.chart.map_slice hs x
  rw [h₅] at h₄
  refine (D.euclidean.leafFrame_apply (D.framedProduct.slab.level s) x i).trans ?_
  exact (congrArg Prod.snd h₄).trans (D.toFramed.frameAt_apply s.property x i).symm

/-- The second fundamental form of a leaf in the coordinate `x`. -/
theorem product_second : D.euclidean.leafK S₃ (D.framedProduct.leaf s) =
    ReferenceLapse.NormalEquation.second D.toFramed.product s.val := by
  funext x
  let b := D.euclidean.leafFrame (D.framedProduct.slab.level s) x
  have h (i j : Fin 3) : D.euclidean.leafK S₃ (D.framedProduct.leaf s) x (b i) (b j) =
      D.toFramed.product.k (s.val,x) (b i) (b j) := by
    have h₁ := D.euclidean.leafK_entry (D.framedProduct.slab.level s) x i j
    have h₂ := (congrArg (D.euclidean.k i j) (D.product_leaf s x)).trans (D.euclidean_k i j (s,x))
    refine (h₁.trans h₂).trans ((D.toFramed.second_entry s.property x i j).symm.trans ?_)
    exact (congrArg₂ (fun u v : X => D.toFramed.product.k (s.val,x) u v) (D.product_frame s x i)
      (D.product_frame s x j)).symm
  refine ContinuousLinearMap.coe_injective (b.ext fun i => ?_)
  exact ContinuousLinearMap.coe_injective (b.ext fun j => h i j)

private theorem intrinsic_congr {b b' k k' : BilinearField S₃ X} (hb : IsRiemannian S₃ b)
    (hb' : IsRiemannian S₃ b') (h : b = b') (h' : k = k')
    (hk : Coarea.RegularTensor S₃ Initial.basis ∞ (Tensor.ofFormField k)) :
    hb.intrinsicSize hk 0 = eLpNorm (R hb') 2 (volumeMeasure hb') +
        eLpNorm (dK hb' (Tensor.ofFormField k')) 2 (volumeMeasure hb') ∧
      tensorH1 hb (Tensor.ofFormField k) = tensorH1 hb' (Tensor.ofFormField k') := by
  subst h
  subst h'
  exact ⟨hb.intrinsicSize_zero hk,rfl⟩

/-- The size `D₀(t) = η + ‖Ric‖₂ + ‖∇k‖₂` and the norm `‖k‖_{H¹}` are those of the slice. -/
theorem product_sizes (η : ℝ) : let hg := D.toFramed.leaf_riemannian s.property
    D.framedProduct.slab.geometricSize η 0 s = ENNReal.ofReal η +
        (eLpNorm (R hg) 2 (volumeMeasure hg) +
          eLpNorm (dK hg (D.toFramed.leafK s.val)) 2 (volumeMeasure hg)) ∧
      tensorH1 (D.euclidean.spatial (D.framedProduct.slab.level s))
        (Tensor.ofFormField (D.euclidean.leafK S₃ (D.framedProduct.leaf s))) =
          tensorH1 hg (D.toFramed.leafK s.val) := by
  intro hg
  have h := intrinsic_congr (D.euclidean.spatial (D.framedProduct.slab.level s)) hg
    (D.product_metric s) (D.product_second s) (D.framedProduct.slab.leafForm_regular s)
  exact ⟨congrArg (ENNReal.ofReal η + ·) h.1,h.2⟩

private theorem hessian_congr {b b' : BilinearField S₃ X} (hb : IsRiemannian S₃ b)
    (hb' : IsRiemannian S₃ b') (h : b = b') {f f' : X → ℝ} (h' : f = f') :
    eLpNorm (fun x => hb.tensorNorm (Tensor.hessian Initial.basis hb.toSmoothMetric f x)) 2
      (volumeMeasure hb) = eLpNorm (Green.LogLapse.P hb' f') 2 (volumeMeasure hb') := by
  subst h
  subst h'
  rfl

/-- The norm of the covariant Hessian of a function on a leaf. -/
theorem hessianSize_restrict {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) :
    hessianSize D.framedProduct (u ∘ incl) s =
      D.toFramed.leafSize s.val 2 (D.toFramed.hessArray u) := by
  have hg := D.toFramed.leaf_riemannian s.property
  refine (hessian_congr (D.euclidean.spatial (D.framedProduct.slab.level s)) hg
    (D.product_metric s) (f' := fun x => u (s.val,x))
    (funext fun x => congrArg (u ∘ incl) (D.product_leaf s x))).trans ?_
  rw [Fields.leafSize,D.toFramed.leaf_volume s.property]
  exact congrArg (eLpNorm · 2 _) (funext fun x => D.toFramed.hessian_len hu s.property x)

end Leaf

end Curvature.LowReference.JetData
