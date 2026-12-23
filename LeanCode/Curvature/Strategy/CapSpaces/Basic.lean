import Curvature.Strategy.CapSpaces.Weak
import Mathlib.MeasureTheory.Function.AEEqFun

/-!
# Real and complex cap spaces on a leaf

Part 7, `st:fd039-1:cap-spaces`. For a smooth Riemannian metric `g` on `ℝ³` with measure
`dμ = √det g dx` the first space consists of the pairs of classes with `v ∈ L⁶(dμ)`, `w ∈ L²(dμ)`
and `dv ∈ L²(dμ)`. The graph space consists of the pairs with `v,w ∈ L⁶(dμ)` and
`dv,dw,∇²v ∈ L²(dμ)`. Both are vector spaces of pairs of a.e. classes and carry the seminorms of the
label. The coordinate spaces are those of the Euclidean metric, see `Coordinates.lean`.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Strategy.CapSpaces

open Sobolev (Domain axis HasWeakDeriv)
open Restart.Completed

local notation "X" => Domain 3

variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] {G : LeafMetric} {v w : X → 𝕜}
    {p q : X → X →L[ℝ] 𝕜} {A C : X → X →L[ℝ] X →L[ℝ] 𝕜}

section Sizes

/-- The size `‖p‖_{L²(dμ)}` of a covector field with geometric length. -/
def size₁ (G : LeafMetric) (p : X → X →L[ℝ] 𝕜) : ℝ≥0∞ :=
  eLpNorm (fun x => length (G.form x) (p x)) 2 G.measure

/-- The size `‖A‖_{L²(dμ)}` of a tensor field of rank two with geometric length. -/
def size₂ (G : LeafMetric) (A : X → X →L[ℝ] X →L[ℝ] 𝕜) : ℝ≥0∞ :=
  eLpNorm (fun x => length₂ (G.form x) (A x)) 2 G.measure

theorem size₁_congr (h : p =ᵐ[volume] q) : size₁ G p = size₁ G q :=
  eLpNorm_congr_ae (G.measure_ac.ae_le (h.mono fun x hx => by simp only [hx]))

theorem size₂_congr (h : A =ᵐ[volume] C) : size₂ G A = size₂ G C :=
  eLpNorm_congr_ae (G.measure_ac.ae_le (h.mono fun x hx => by simp only [hx]))

theorem size₁_mono {q : X → X →L[ℝ] 𝕜'} {k : ℝ} (hk : 0 ≤ k) (h : ∀ x u, ‖p x u‖ ≤ k * ‖q x u‖) :
    size₁ G p ≤ ENNReal.ofReal k * size₁ G q := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
  rw [norm_length,norm_length]
  exact length_mono (G.positive x) hk (h x)

theorem size₂_mono {C : X → X →L[ℝ] X →L[ℝ] 𝕜'} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ x u u', ‖A x u u'‖ ≤ k * ‖C x u u'‖) : size₂ G A ≤ ENNReal.ofReal k * size₂ G C := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
  rw [norm_length₂,norm_length₂]
  exact length₂_mono (G.positive x) hk (h x)

theorem size₁_add (hp : AEStronglyMeasurable p volume) (hq : AEStronglyMeasurable q volume) :
    size₁ G (p + q) ≤ size₁ G p + size₁ G q := by
  refine le_trans (eLpNorm_mono_ae (g := fun x => length (G.form x) (p x) + length (G.form x) (q x))
    (.of_forall fun x => ?_)) (eLpNorm_add_le ((length_measurable G hp).mono_ac G.measure_ac)
      ((length_measurable G hq).mono_ac G.measure_ac) (by norm_num))
  rw [norm_length]
  exact ((G.positive x).length_add_le _ _).trans (le_abs_self _)

theorem size₂_add (hA : AEStronglyMeasurable A volume) (hC : AEStronglyMeasurable C volume) :
    size₂ G (A + C) ≤ size₂ G A + size₂ G C := by
  refine le_trans (eLpNorm_mono_ae
    (g := fun x => length₂ (G.form x) (A x) + length₂ (G.form x) (C x))
    (.of_forall fun x => ?_)) (eLpNorm_add_le ((length₂_measurable G hA).mono_ac G.measure_ac)
      ((length₂_measurable G hC).mono_ac G.measure_ac) (by norm_num))
  rw [norm_length₂]
  exact (length₂_add_le (G.positive x) _ _).trans (le_abs_self _)

end Sizes

section Chosen

open Classical in
/-- The weak differential of `v`, with the value zero when there is none. -/
def differential (v : X → 𝕜) : X → X →L[ℝ] 𝕜 :=
  if h : ∃ p, HasDifferential v p then h.choose else 0

open Classical in
/-- The Hessian of `v` on the leaf, with the value zero when there is none. -/
def hessian (G : LeafMetric) (v : X → 𝕜) : X → X →L[ℝ] X →L[ℝ] 𝕜 :=
  if h : ∃ A, HasHessian G (differential v) A then h.choose else 0

theorem differential_spec (h : ∃ p, HasDifferential v p) : HasDifferential v (differential v) := by
  rw [differential,dif_pos h]
  exact h.choose_spec

theorem hessian_spec (h : ∃ A, HasHessian G (differential v) A) :
    HasHessian G (differential v) (hessian G v) := by
  rw [hessian,dif_pos h]
  exact h.choose_spec

theorem HasDifferential.eq (h : HasDifferential v p) : differential v =ᵐ[volume] p :=
  (differential_spec ⟨p,h⟩).unique h

theorem HasHessian.eq (hp : HasDifferential v p) (h : HasHessian G p A) :
    HasHessian G (differential v) A ∧ hessian G v =ᵐ[volume] A :=
  have h' := h.congr hp.eq.symm .rfl
  ⟨h',(hessian_spec ⟨A,h'⟩).unique h'⟩

theorem differential_congr (h : v =ᵐ[volume] w) : differential v = differential w := by
  have : HasDifferential v = HasDifferential w := funext fun p => propext
    ⟨fun hp => hp.congr h .rfl,fun hp => hp.congr h.symm .rfl⟩
  unfold differential
  rw [this]

theorem hessian_congr (h : v =ᵐ[volume] w) : hessian G v = hessian G w := by
  unfold hessian
  rw [differential_congr h]

end Chosen

section Classes

/-- The scalars with `v ∈ L⁶(dμ)` and `dv ∈ L²(dμ)`. -/
structure IsFirst (G : LeafMetric) (v : X → 𝕜) : Prop where
  six : MemLp v 6 G.measure
  weak : ∃ p, HasDifferential v p
  square : size₁ G (differential v) < ⊤

/-- The condition `∇²v ∈ L²(dμ)`. -/
structure IsSecond (G : LeafMetric) (v : X → 𝕜) : Prop where
  weak : ∃ A, HasHessian G (differential v) A
  square : size₂ G (hessian G v) < ⊤

theorem IsFirst.congr (h : IsFirst G v) (hv : v =ᵐ[volume] w) : IsFirst G w where
  six := h.six.ae_eq (G.measure_ac.ae_le hv)
  weak := h.weak.imp fun _ hp => hp.congr hv .rfl
  square := differential_congr hv ▸ h.square

theorem IsSecond.congr (h : IsSecond G v) (hv : v =ᵐ[volume] w) : IsSecond G w where
  weak := differential_congr hv ▸ h.weak
  square := hessian_congr (G := G) hv ▸ h.square

theorem differential_add (hv : ∃ p, HasDifferential v p) (hw : ∃ p, HasDifferential w p) :
    differential (v + w) =ᵐ[volume] differential v + differential w :=
  ((differential_spec hv).add (differential_spec hw)).eq

theorem differential_comp (hv : ∃ p, HasDifferential v p) (T : 𝕜 →L[ℝ] 𝕜') :
    differential (T ∘ v) =ᵐ[volume] fun x => T.comp (differential v x) :=
  ((differential_spec hv).comp T).eq

theorem size₁_differential_add (hv : ∃ p, HasDifferential v p) (hw : ∃ p, HasDifferential w p) :
    size₁ G (differential (v + w)) ≤ size₁ G (differential v) + size₁ G (differential w) := by
  rw [size₁_congr (differential_add hv hw)]
  exact size₁_add (differential_spec hv).measurable (differential_spec hw).measurable

theorem size₁_differential_comp (hv : ∃ p, HasDifferential v p) {T : 𝕜 →L[ℝ] 𝕜'} {k : ℝ}
    (hk : 0 ≤ k) (hT : ∀ z, ‖T z‖ ≤ k * ‖z‖) :
    size₁ G (differential (T ∘ v)) ≤ ENNReal.ofReal k * size₁ G (differential v) := by
  rw [size₁_congr (differential_comp hv T)]
  exact size₁_mono hk fun x u => hT _

theorem IsFirst.add (hv : IsFirst G v) (hw : IsFirst G w) : IsFirst G (v + w) where
  six := hv.six.add hw.six
  weak := ⟨_,(differential_spec hv.weak).add (differential_spec hw.weak)⟩
  square := (size₁_differential_add hv.weak hw.weak).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hv.square,hw.square⟩)

theorem IsFirst.comp (hv : IsFirst G v) (T : 𝕜 →L[ℝ] 𝕜') : IsFirst G (T ∘ v) where
  six := T.comp_memLp' hv.six
  weak := ⟨_,(differential_spec hv.weak).comp T⟩
  square := (size₁_differential_comp hv.weak (norm_nonneg T) T.le_opNorm).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.square)

theorem hessian_add (hv : IsFirst G v) (hw : IsFirst G w) (hv' : IsSecond G v)
    (hw' : IsSecond G w) : HasHessian G (differential (v + w)) (hessian G v + hessian G w) ∧
      hessian G (v + w) =ᵐ[volume] hessian G v + hessian G w :=
  HasHessian.eq ((differential_spec hv.weak).add (differential_spec hw.weak))
    ((hessian_spec hv'.weak).add (hessian_spec hw'.weak))

theorem hessian_comp (hv : ∃ p, HasDifferential v p)
    (hv' : ∃ A, HasHessian G (differential v) A) (T : 𝕜 →L[ℝ] 𝕜') :
    HasHessian G (differential (T ∘ v))
        (fun x => (ContinuousLinearMap.compL ℝ X 𝕜 𝕜' T).comp (hessian G v x)) ∧
      hessian G (T ∘ v) =ᵐ[volume]
        fun x => (ContinuousLinearMap.compL ℝ X 𝕜 𝕜' T).comp (hessian G v x) :=
  HasHessian.eq ((differential_spec hv).comp T) ((hessian_spec hv').comp T)

theorem hessian_measurable (hv : IsFirst G v) (hv' : IsSecond G v) :
    AEStronglyMeasurable (hessian G v) volume :=
  (hessian_spec hv'.weak).measurable (differential_spec hv.weak).measurable

theorem size₂_hessian_add (hv : IsFirst G v) (hw : IsFirst G w) (hv' : IsSecond G v)
    (hw' : IsSecond G w) :
    size₂ G (hessian G (v + w)) ≤ size₂ G (hessian G v) + size₂ G (hessian G w) := by
  rw [size₂_congr (hessian_add hv hw hv' hw').2]
  exact size₂_add (hessian_measurable hv hv') (hessian_measurable hw hw')

theorem size₂_hessian_comp (hv : IsFirst G v) (hv' : IsSecond G v) {T : 𝕜 →L[ℝ] 𝕜'} {k : ℝ}
    (hk : 0 ≤ k) (hT : ∀ z, ‖T z‖ ≤ k * ‖z‖) :
    size₂ G (hessian G (T ∘ v)) ≤ ENNReal.ofReal k * size₂ G (hessian G v) := by
  rw [size₂_congr (hessian_comp hv.weak hv'.weak T).2]
  exact size₂_mono hk fun x u u' => hT _

theorem IsSecond.add (hv' : IsSecond G v) (hw' : IsSecond G w) (hv : IsFirst G v)
    (hw : IsFirst G w) : IsSecond G (v + w) where
  weak := ⟨_,(hessian_add hv hw hv' hw').1⟩
  square := (size₂_hessian_add hv hw hv' hw').trans_lt
    (ENNReal.add_lt_top.mpr ⟨hv'.square,hw'.square⟩)

theorem IsSecond.comp (hv' : IsSecond G v) (hv : IsFirst G v) (T : 𝕜 →L[ℝ] 𝕜') :
    IsSecond G (T ∘ v) where
  weak := ⟨_,(hessian_comp hv.weak hv'.weak T).1⟩
  square := (size₂_hessian_comp hv hv' (norm_nonneg T) T.le_opNorm).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv'.square)

/-- Smooth functions of compact support, in particular zero. -/
theorem HasDifferential.of_smooth (hv : ContDiff ℝ ∞ v) : HasDifferential v (fderiv ℝ v) :=
  fun i => Sobolev.hasWeakDeriv_of_contDiffOn (hv.of_le (by simp)).contDiffOn (axis i)

end Classes

end Curvature.Strategy.CapSpaces
