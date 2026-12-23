import Curvature.DivCurl.LeafRecovery.Low
import Curvature.Geometry.IsometricPullbacks.Volume
import Curvature.Measure.Coarea.NullSetting.Smooth
import Curvature.Optical.Lapse.Leaf.Estimates
import Curvature.Strategy.Bootstrap.Arrays
import Curvature.Strategy.Framed.Labels
import Curvature.Strategy.NormalGraph.SecondDerivative
import Curvature.Strategy.Norms

/-!
# Slice norms in normal labels

For `st:strategyoftheproof:normal-distortion:low-norms`. The label maps preserve the leaf volumes,
so the norms of a slab may be computed in any normal labels. By Fatou in the fixed initial labels
an essential bound in time holds on every leaf, at the caps too. In labels comparable with the
Euclidean metric the sixth norm of a smooth array is bounded by its spatial frame derivatives.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open NormalLapse.Product (G)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

universe u
variable (S : Slab.{u})

/-- An essential bound for the leaf norms of a continuous function holds at every time. -/
theorem slice_le_mixed {f : S.M → ℝ} (hf : Continuous f) (q : ℝ≥0∞) (u : S.J) :
    S.slice q f u ≤ S.mixed (Ioo 0 S.τ) ⊤ q f := by
  let B := S.mixed (Ioo 0 S.τ) ⊤ q f
  have h : ∀ᵐ r : ℝ, r ∈ Ioo 0 S.τ → S.slice q f r ≤ B := by
    refine (ae_restrict_iff' measurableSet_Ioo).mp ?_
    have hB : B = essSup (fun r => ‖S.slice q f r‖ₑ) (volume.restrict (Ioo 0 S.τ)) := by
      change eLpNorm _ _ _ = _
      rw [eLpNorm_exponent_top]
      rfl
    rw [hB]
    exact ENNReal.ae_le_essSup fun r => ‖S.slice q f r‖ₑ
  have hc : (u:ℝ) ∈ closure (Ioo 0 S.τ ∩ {r | r ∈ Ioo 0 S.τ → S.slice q f r ≤ B}) := by
    refine closure_minimal ((Measure.dense_of_ae h).open_subset_closure_inter isOpen_Ioo)
      isClosed_closure ?_
    rw [closure_Ioo S.positive.ne]
    exact u.property
  obtain ⟨r,hr,hl⟩ := mem_closure_iff_seq_limit.mp hc
  let v (n : ℕ) : S.J := ⟨r n,Ioo_subset_Icc_self (hr n).1⟩
  have hv : Tendsto v atTop (𝓝 u) := tendsto_subtype_rng.mpr hl
  have hC : Continuous fun z : S.J × S.Leaf S.zero => f (S.home z) := hf.comp S.home.continuous
  have hh (z : S.Leaf S.zero) :
      Tendsto (fun n => f (S.X (r n,z))) atTop (𝓝 (f (S.X (u,z)))) :=
    (hC.tendsto (u,z)).comp (hv.prodMk_nhds tendsto_const_nhds)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n z => f (S.X (r n,z))) (fun n => ?_) _
    (.of_forall hh)).trans ?_
  · exact (hC.comp (Continuous.prodMk_right (v n))).aestronglyMeasurable
  · exact (liminf_le_liminf (.of_forall fun n => (hr n).2 (hr n).1)).trans_eq (liminf_const _)

section Labels

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {F : ℝ × N → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)

/-- The leaf norms of a slab in arbitrary normal labels. -/
theorem label_slice [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] (q : ℝ≥0∞)
    (f : S.M → ℝ) (s : S.J) : eLpNorm (fun x => f (F (s,x))) q
      (volumeMeasure (P.slice_metric s.property)) = S.slice q f s := by
  let d := (parametrization P).diffeo S.maximal.space s
  have hm : MeasurePreserving d (volumeMeasure (P.slice_metric s.property)) (S.μ s) :=
    IsometricPullback.measure_preserving d (P.slice_metric s.property) (S.riemannian s)
      ((parametrization P).metric_pullback S.maximal.space s).symm b₃
  rw [S.slice_eq,← hm.map_eq]
  exact (d.toHomeomorph.measurableEmbedding.eLpNorm_map_measure
    (f := d) (g := fun z : S.Leaf s => f z.val)).symm

/-- The observer length of the curvature at a label is the length of the frame array. -/
theorem curvature_label (s : S.J) (x : N) :
    (label_vacuum S.maximal P s).ambientLength x = S.len S.R (F (s,x)) := by
  let H := label_vacuum S.maximal P s
  let L := label_level P s
  let b : DivCurl.Frame H.spatial x :=
    ⟨S.setting.leafFrame L x,fun i k => S.setting.leafFrame_orthonormal L x i k⟩
  have hb (a : Fin 4) : H.adapted b a = S.e a (F (s,x)) := by
    refine Fin.cases ?_ (fun i => ?_) a
    · exact (H.adapted_zero b).trans (S.first _).symm
    · refine (H.adapted_succ b i).trans ?_
      have h₁ : b.val i = S.setting.leafE S₃ (NormalLapse.leaf F s) i x :=
        S.setting.leafFrame_apply L x i
      rw [h₁]
      exact S.setting.push_leafE L i x
  have hR (i j k l : Fin 4) : H.ambientArray b i j k l = S.R (i,j,k,l) (F (s,x)) := by
    rw [DivCurl.MaximalVacuum.ambientArray,hb,hb,hb,hb]
    rfl
  rw [H.ambientLength_frame b,DivCurl.spacetimeNorm,Slab.len,arrayNorm]
  simp only [Fintype.sum_prod_type,hR]

/-- The contracted Gauss equation bounds the Ricci tensor of a leaf. -/
theorem ricci_le (s : S.J) (x : N) : (P.slice_metric s.property).tensorNorm
    ((P.slice_metric s.property).ricciJetTensor 0 x) ≤
      S.len S.R (F (s,x)) / 2 + S.len S.A (F (s,x)) ^ 2 := by
  let H := label_vacuum S.maximal P s
  obtain ⟨b⟩ := DivCurl.frame_nonempty H.spatial H.spatial_dim x
  have h := (le_abs_self _).trans (H.ricciLength_bound b (H.components b).1)
  have h₁ : H.ricciLength x = (P.slice_metric s.property).tensorNorm
      ((P.slice_metric s.property).ricciJetTensor 0 x) := by
    rw [DivCurl.MaximalVacuum.ricciLength,← H.ricci_zeroth]
    rfl
  have h₂ : H.kLength x ≤ S.len S.A (F (s,x)) := second_le S (label_level P s) x
  rw [h₁,curvature_label S P s x,abs_of_nonneg (S.len_nonneg _ _)] at h
  exact h.trans (add_le_add le_rfl (pow_le_pow_left₀ (H.kLength_nonneg x) h₂ 2))

end Labels

section Sobolev

variable {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)
    {ι : Type*} [Fintype ι] {U : ι → S.M → ℝ}

include P

/-- The curvature is continuous on a leaf with global labels. -/
theorem continuous_curvature (s : S.J) : Continuous fun x => S.len S.R (F (s,x)) := by
  have hR (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Continuous fun x : X => S.R a (F (s,x)) := by
    have h := (Optical.Lapse.Labels.framed P S.setting).R_smooth a
    refine (Optical.Lapse.Framed.slice_smooth h s.property).continuous.congr fun x => ?_
    have hz : ((s:ℝ),x) ∈ Optical.Lapse.slab S.τ := ⟨s.property,mem_univ _⟩
    exact Optical.Lapse.Labels.R_push (P := P) (C := S.setting) hz a
  exact (continuous_finsetSum _ fun a _ => (hR a).pow 2).sqrt

/-- The Sobolev bound of a smooth array on a leaf with comparable labels. -/
theorem slice_six (hU : ∀ a, SmoothScalar A₄ (U a)) {Q : ℝ} (hQ : 1 ≤ Q) (s : S.J)
    (hc : Comparable (G A₄ S.g F s) Q) (h₂ : S.slice 2 (S.len U) s < ⊤) :
    S.slice 6 (S.len U) s ≤
      ENNReal.ofReal (Sobolev.S₃ * Q ^ (3/2:ℝ)) * S.slice 2 (S.len (S.grad U)) s := by
  classical
  let L := label_level P s
  let hg := P.slice_metric s.property
  let v (x : X) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun a => U a (F (s,x))
  have hj : ContMDiff S₃ A₄ ∞ (NormalLapse.leaf F s) := P.leaf_smooth s.property
  have hs (a : ι) : ContMDiff A₄ 𝓘(ℝ,ℝ) ∞ (U a) := Coarea.scalar_contMDiff (hU a)
  have hv : ContDiff ℝ ∞ v :=
    contDiff_euclidean.mpr fun a => contMDiff_iff_contDiff.mp ((hs a).comp hj)
  have hn (x : X) : ‖v x‖ = S.len U (F (s,x)) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  have hd (x : X) : Elliptic.ReferenceLapse.covectorLength hg (mvfderiv S₃ v x) =
      S.len (S.grad U) (F (s,x)) := by
    rw [Elliptic.ReferenceLapse.covectorLength_frame hg
      (B := S.setting.leafFrame L x) (fun i k => S.setting.leafFrame_orthonormal L x i k),
      Slab.len,arrayNorm,Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs,sq_abs]
    congr 1
    have h₁ : HasMFDerivAt S₃ 𝓘(ℝ,EuclideanSpace ℝ ι) v x
        (mfderiv S₃ 𝓘(ℝ,EuclideanSpace ℝ ι) v x) :=
      ((contMDiff_iff_contDiff.mpr hv).mdifferentiable (by simp) x).hasMFDerivAt
    have h₂ : HasFDerivAt v (fderiv ℝ v x) x := (hv.differentiable (by simp) x).hasFDerivAt
    have h₃ := (EuclideanSpace.proj a : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp x h₂
    have h₄ : fderiv ℝ (fun y => U a (F (s,y))) x = (EuclideanSpace.proj a).comp (fderiv ℝ v x) :=
      h₃.fderiv
    have h₅ := mfderiv_comp_apply x ((hs a).mdifferentiable (by simp) (F (s,x)))
      (hj.mdifferentiable (by simp) x) (S.setting.leafE S₃ (NormalLapse.leaf F s) i x)
    rw [S.setting.leafFrame_apply L,Slab.grad,S.d_apply]
    have h₆ : (mvfderiv S₃ v x (S.setting.leafE S₃ (NormalLapse.leaf F s) i x) :
        EuclideanSpace ℝ ι) a = mvfderiv S₃ (fun y => U a (F (s,y))) x
          (S.setting.leafE S₃ (NormalLapse.leaf F s) i x) := by
      have h₇ : mvfderiv S₃ v x = fderiv ℝ v x := mfderiv_eq_fderiv
      have h₈ : mvfderiv S₃ (fun y => U a (F (s,y))) x = fderiv ℝ (fun y => U a (F (s,y))) x :=
        mfderiv_eq_fderiv
      rw [h₇,h₈,h₄]
      rfl
    rw [h₆]
    exact h₅.trans (congrArg (mvfderiv A₄ (U a) (F (s,x))) (S.setting.push_leafE L i x))
  have hN (q : ℝ≥0∞) : eLpNorm v q (volumeMeasure hg) = S.slice q (S.len U) s := by
    rw [← eLpNorm_norm]
    simp only [hn]
    exact label_slice S P q _ s
  have hc' : Comparable (GlobalChart.metric (G A₄ S.g F s) Optical.Lapse.cartesian) Q := by
    rw [Optical.Lapse.cartesian_metric]
    exact hc
  have h := Elliptic.ReferenceLapse.array_six hg Optical.Lapse.cartesian b₃ hQ hc'
    (contMDiff_iff_contDiff.mpr hv) (.inl ((hN 2).trans_lt h₂))
  refine (hN 6).symm.trans_le (h.trans_eq ?_)
  congr 1
  refine Eq.trans ?_ (label_slice S P 2 (S.len (S.grad U)) s)
  exact congrArg (fun f => eLpNorm f 2 (volumeMeasure hg)) (funext hd)

end Sobolev

end Curvature.Strategy.NormalGraph
