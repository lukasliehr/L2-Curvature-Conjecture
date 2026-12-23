import Curvature.FIO.Spectral
import Curvature.ProductSlab.Completed.CapGraph.Sizes

/-!
# Spaces of spectral pairs with a cap map

For `st:fb179-1:cap-graph`. The space `X_*` is a linear subspace of the measurable spectral pairs h,
modulo equality almost everywhere, with `λh ∈ L²(dξ;ℂ²)`, together with a linear bijection `A₀` onto
the completed graph space. Its norm is `‖λh‖₂ + θ‖dv‖_{L²(g)}`, where v is the position of `A₀h`. If
`A₀` is bounded in both directions, the space is complete and separable, and it is determined by
the values of `A₀` on the smooth pairs with compact support away from zero.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (Form)
open _root_.Curvature.Sobolev (Gradient)
open Restart.Completed
open FIO.Spectral (Weighted Core homogeneous)

variable {g : Space → Form Space} {Λ L : ℝ} {θ : Ioc (0:ℝ) 1}

/-- The norm `D_g + θZ` of the completed graph space on the slice. -/
def capSize (g : Space → Form Space) (y : Graph θ) : ℝ :=
  (sizeTwo g y).toReal + θ * (sizeZ g (Graph.position y)).toReal

theorem position_size (h : ∃ Λ L, SliceMetric g Λ L) (c : ℂ) (x y : Graph θ) :
    (sizeZ g (Graph.position (c • x))).toReal = ‖c‖ * (sizeZ g (Graph.position x)).toReal ∧
    (sizeZ g (Graph.position (x + y))).toReal ≤
      (sizeZ g (Graph.position x)).toReal + (sizeZ g (Graph.position y)).toReal := by
  obtain ⟨Λ,L,hG⟩ := h
  constructor
  · rw [map_smul,slice_sizeZ_smul,ENNReal.toReal_mul,toReal_enorm]
  · have h := slice_sizeZ_triangle hG (Graph.position (x + y)) (Graph.position x)
    rw [← map_sub,add_sub_cancel_left] at h
    have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨slice_sizeZ_top hG _,
      slice_sizeZ_top hG _⟩) h
    rwa [ENNReal.toReal_add (slice_sizeZ_top hG _) (slice_sizeZ_top hG _)] at h₁

/-- A complex linear space of spectral pairs h with `λh ∈ L²` and a linear bijection onto the
completed graph space over a slice whose metric satisfies the hypotheses of the spaces lemma. -/
structure CapGraph (g : Space → Form Space) (θ : Ioc (0:ℝ) 1) where
  metric : ∃ Λ L, SliceMetric g Λ L
  space : Submodule ℂ Weighted
  cap : space ≃ₗ[ℂ] Graph θ

namespace CapGraph

variable (A : CapGraph g θ)

/-- The space `X_*` of spectral pairs. It does not carry the norm of the ambient space. -/
def Pairs : Type := A.space

instance : AddCommGroup A.Pairs := inferInstanceAs (AddCommGroup A.space)

instance : Module ℂ A.Pairs := inferInstanceAs (Module ℂ A.space)

/-- The spectral pair as an element of the space of all h with `λh ∈ L²`. -/
def pair : A.Pairs →ₗ[ℂ] Weighted := A.space.subtype

/-- The cap map `A₀`. -/
def map : A.Pairs ≃ₗ[ℂ] Graph θ := A.cap

theorem pair_injective : Function.Injective A.pair := Subtype.val_injective

instance : Norm A.Pairs :=
  ⟨fun h => ‖A.pair h‖ + θ * (sizeZ g (Graph.position (A.map h))).toReal⟩

/-- `‖h‖_{X_*} = ‖λh‖₂ + θ‖dv‖_{L²(g)}`. -/
theorem norm_eq (h : A.Pairs) :
    ‖h‖ = ‖A.pair h‖ + θ * (sizeZ g (Graph.position (A.map h))).toReal := rfl

theorem norm_scale (c : ℂ) (h : A.Pairs) : ‖c • h‖ = ‖c‖ * ‖h‖ := by
  have h₁ : ‖A.pair (c • h)‖ = ‖c‖ * ‖A.pair h‖ := (congrArg _ (A.pair.map_smul c h)).trans
    (norm_smul c _)
  have h₂ : A.map (c • h) = c • A.map h := A.map.map_smul c h
  rw [norm_eq,norm_eq,h₁,h₂,(position_size A.metric c (A.map h) 0).1]
  ring

theorem norm_triangle (x y : A.Pairs) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  have h₁ : ‖A.pair (x + y)‖ ≤ ‖A.pair x‖ + ‖A.pair y‖ := (congrArg _ (A.pair.map_add x y)).trans_le
    (norm_add_le _ _)
  have h₂ : A.map (x + y) = A.map x + A.map y := A.map.map_add x y
  have h₃ := mul_le_mul_of_nonneg_left (position_size A.metric 0 (A.map x) (A.map y)).2
    θ.2.1.le
  rw [norm_eq,norm_eq,norm_eq,h₂]
  linarith

theorem norm_zero_iff (h : A.Pairs) : ‖h‖ = 0 ↔ h = 0 := by
  have hz : 0 ≤ (θ:ℝ) * (sizeZ g (Graph.position (A.map h))).toReal :=
    mul_nonneg θ.2.1.le ENNReal.toReal_nonneg
  refine ⟨fun h₀ => ?_,fun h₀ => ?_⟩
  · rw [norm_eq] at h₀
    have h₁ : ‖A.pair h‖ = 0 := by linarith [norm_nonneg (A.pair h)]
    exact A.pair_injective ((norm_eq_zero.mp h₁).trans A.pair.map_zero.symm)
  · have h₁ := A.norm_scale 0 h
    rwa [zero_smul,norm_zero,zero_mul,← h₀] at h₁

theorem pairs_core : NormedSpace.Core ℂ A.Pairs where
  norm_nonneg _ := add_nonneg (norm_nonneg _) (mul_nonneg θ.2.1.le ENNReal.toReal_nonneg)
  norm_smul := A.norm_scale
  norm_triangle := A.norm_triangle
  norm_eq_zero_iff := A.norm_zero_iff

instance : NormedAddCommGroup A.Pairs := .ofCore A.pairs_core

instance : NormedSpace ℂ A.Pairs := .ofCore A.pairs_core

theorem pair_le (h : A.Pairs) : ‖A.pair h‖ ≤ ‖h‖ :=
  le_add_of_nonneg_right (mul_nonneg θ.2.1.le ENNReal.toReal_nonneg)

/-- `A₀` is bounded in both directions between the norm of `X_*` and the graph norm `D_g + θZ`, with
the constants c' for `A₀` and c for the inverse, and the pairs of smooth functions with compact
support away from zero form a dense subspace of `X_*`. -/
structure Bounded (c c' : ℝ) : Prop where
  inverse : ∀ y : Graph θ, ‖A.map.symm y‖ ≤ c * capSize g y
  forward : ∀ h : A.Pairs, capSize g (A.map h) ≤ c' * ‖h‖
  core : ∀ u : Core, ∃ h : A.Pairs, A.pair h = homogeneous u
  dense : Dense {h : A.Pairs | ∃ u : Core, A.pair h = homogeneous u}

variable {A} {A' : CapGraph g θ} {c c' d d' : ℝ}

/-- The graph norm on the slice is equivalent to the norm of the completed graph space. -/
theorem capSize_equiv (hG : SliceMetric g Λ L) (y : Graph θ) :
    capSize g y ≤ graphConstant Λ * (1 + L) * ‖y‖ ∧
      ‖y‖ ≤ graphConstant Λ * (1 + L) * capSize g y := by
  have hC : 0 ≤ graphConstant Λ * (1 + L) :=
    (Real.rpow_nonneg hG.pos.le _).trans (constant_bounds hG).1
  have h₀ : sizeTwo g y + ENNReal.ofReal θ * sizeZ g (Graph.position y) =
      ENNReal.ofReal (capSize g y) := by
    rw [capSize,ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg θ.2.1.le
      ENNReal.toReal_nonneg),ENNReal.ofReal_mul θ.2.1.le,
      ENNReal.ofReal_toReal (slice_sizeTwo_top hG y),ENNReal.ofReal_toReal (slice_sizeZ_top hG _)]
  have hp : 0 ≤ capSize g y := add_nonneg ENNReal.toReal_nonneg (mul_nonneg θ.2.1.le
    ENNReal.toReal_nonneg)
  have h := graph_equivalence hG y
  rw [h₀,← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul hC] at h
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (norm_nonneg _))).mp h.1,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hp)).mp h.2⟩

/-- The inverse of the cap map as a bounded operator. -/
theorem Bounded.exists_inverse (hA : A.Bounded c c') :
    ∃ T : Graph θ →L[ℂ] A.Pairs, ∀ y, T y = A.map.symm y := by
  obtain ⟨Λ,L,hG⟩ := A.metric
  refine ⟨A.map.symm.toLinearMap.mkContinuous (|c| * (graphConstant Λ * (1 + L)))
    fun y => ?_,fun _ => rfl⟩
  refine (hA.inverse y).trans ?_
  have hp : 0 ≤ capSize g y := add_nonneg ENNReal.toReal_nonneg (mul_nonneg θ.2.1.le
    ENNReal.toReal_nonneg)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self c) hp).trans
    (mul_le_mul_of_nonneg_left (capSize_equiv hG y).1 (abs_nonneg _))

/-- The cap map as an isomorphism of Banach spaces. -/
theorem Bounded.exists_equiv (hA : A.Bounded c c') :
    ∃ T : A.Pairs ≃L[ℂ] Graph θ, ∀ h, T h = A.map h := by
  obtain ⟨T,hT⟩ := hA.exists_inverse
  obtain ⟨Λ,L,hG⟩ := A.metric
  have hC : 0 ≤ graphConstant Λ * (1 + L) :=
    (Real.rpow_nonneg hG.pos.le _).trans (constant_bounds hG).1
  let U : A.Pairs →L[ℂ] Graph θ := A.map.toLinearMap.mkContinuous
    (graphConstant Λ * (1 + L) * c') fun h => by
      rw [mul_assoc]
      exact (capSize_equiv hG _).2.trans (mul_le_mul_of_nonneg_left (hA.forward h) hC)
  exact ⟨.equivOfInverse U T (fun h => (hT _).trans (A.map.symm_apply_apply h))
    fun y => (congrArg A.map (hT y)).trans (A.map.apply_symm_apply y),fun _ => rfl⟩

/-- `X_*` is a Banach space. -/
theorem Bounded.complete (hA : A.Bounded c c') : CompleteSpace A.Pairs := by
  obtain ⟨T,-⟩ := hA.exists_equiv
  exact (completeSpace_congr (e := T.toLinearEquiv.toEquiv) T.isUniformEmbedding).mpr inferInstance

theorem graph_countable : SecondCountableTopology (Graph θ) := by
  haveI : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  haveI h₀ : SecondCountableTopology (Lp (Gradient 3 ℂ) 2 (volume : Measure Space)) := inferInstance
  haveI h₁ : SecondCountableTopology Hessians := inferInstance
  haveI h₂ : SecondCountableTopology HomOne :=
    gradientL.isometry.isEmbedding.secondCountableTopology
  haveI h₃ : SecondCountableTopology (WithLp 1 (HomOne × HomOne)) := inferInstance
  haveI h₄ : SecondCountableTopology (WithLp 1 (Hessians × WithLp 1 (HomOne × HomOne))) :=
    inferInstance
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- `X_*` is separable. -/
theorem Bounded.separable (hA : A.Bounded c c') : SeparableSpace A.Pairs := by
  haveI := graph_countable (θ := θ)
  obtain ⟨T,-⟩ := hA.exists_equiv
  haveI := T.toHomeomorph.secondCountableTopology
  infer_instance

/-- The space `X_*`, its norm and the cap map are determined by the values of the cap map on the
pairs of smooth functions with compact support away from zero. -/
theorem Bounded.unique (hA : A.Bounded c c') (hA' : A'.Bounded d d')
    (h : ∀ (u : Core) (k : A.Pairs) (k' : A'.Pairs), A.pair k = homogeneous u →
      A'.pair k' = homogeneous u → A.map k = A'.map k') : A = A' := by
  obtain ⟨T,hT⟩ := hA.exists_inverse
  obtain ⟨T',hT'⟩ := hA'.exists_inverse
  obtain ⟨U,hU⟩ := hA.exists_equiv
  let P : A.Pairs →L[ℂ] Weighted := A.pair.mkContinuous 1 fun h => by
    rw [one_mul]
    exact A.pair_le h
  let P' : A'.Pairs →L[ℂ] Weighted := A'.pair.mkContinuous 1 fun h => by
    rw [one_mul]
    exact A'.pair_le h
  have hd : Dense (U '' {h : A.Pairs | ∃ u : Core, A.pair h = homogeneous u}) :=
    U.surjective.denseRange.dense_image U.continuous hA.dense
  have he : P.comp T = P'.comp T' := by
    refine DFunLike.coe_injective
      (Continuous.ext_on hd (P.comp T).continuous (P'.comp T').continuous ?_)
    rintro _ ⟨k,⟨u,hu⟩,rfl⟩
    obtain ⟨k',hk'⟩ := hA'.core u
    have e₁ : T (U k) = k := by rw [hT,hU,LinearEquiv.symm_apply_apply]
    have e₂ : T' (U k) = k' := by rw [hT',hU,h u k k' hu hk',LinearEquiv.symm_apply_apply]
    change P (T (U k)) = P' (T' (U k))
    rw [e₁,e₂]
    exact hu.trans hk'.symm
  have hp (y : Graph θ) : A.pair (A.map.symm y) = A'.pair (A'.map.symm y) := by
    have := DFunLike.congr_fun he y
    change P (T y) = P' (T' y) at this
    rwa [hT,hT'] at this
  have hs : A.space = A'.space := by
    ext z
    constructor <;> intro hz
    · have := hp (A.cap ⟨z,hz⟩)
      rw [show A.map.symm (A.cap ⟨z,hz⟩) = ⟨z,hz⟩ from A.cap.symm_apply_apply _] at this
      have h₁ : z = A'.pair (A'.map.symm (A.cap ⟨z,hz⟩)) := this
      rw [h₁]
      exact (A'.map.symm (A.cap ⟨z,hz⟩)).2
    · have := hp (A'.cap ⟨z,hz⟩)
      rw [show A'.map.symm (A'.cap ⟨z,hz⟩) = ⟨z,hz⟩ from A'.cap.symm_apply_apply _] at this
      have h₁ : z = A.pair (A.map.symm (A'.cap ⟨z,hz⟩)) := this.symm
      rw [h₁]
      exact (A.map.symm (A'.cap ⟨z,hz⟩)).2
  obtain ⟨m,X,q⟩ := A
  obtain ⟨m',X',q'⟩ := A'
  obtain rfl : X = X' := hs
  congr 1
  refine LinearEquiv.symm_bijective.injective (LinearEquiv.ext fun y => Subtype.ext ?_)
  exact hp y

end CapGraph
end Curvature.ProductSlab
