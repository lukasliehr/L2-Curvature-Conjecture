import Curvature.Introduction.Development.ObserverTransfer.Cut
import Curvature.Terminal.BufferWindow.Sizes
import Curvature.Terminal.BufferWindow.Slices
import Curvature.Terminal.CoefficientWindow

/-!
# Coefficient records of a time restriction

For Theorem `st:a20-reference-buffer:main`. The restriction of a development to a smaller interval
of times has the same leaf metrics, second forms, lapse and spacetime curvature. The inclusion of
its leaves is an isometry. Hence the geometric window size, the slice hypotheses (S), (K), (E) and
the Cartesian coefficient data are the same, and a coefficient record on a window contained in the
smaller interval is a coefficient record of the restriction with the same constants.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold leafDiffeomorph)

local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {D : MaximalData.{u}} {E L M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace L] [TopologicalSpace M] [ChartedSpace L M]
    {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {J K : Time.Forward} {h : BilinearField I M} {t : M → ℝ}
    {ι : D.M → M} {F : ℝ × D.M → M} [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)] (d : Development D I J h t ι F)
    (hK : K.carrier ⊆ J.carrier)

attribute [local instance] Temporal.Space.leaf_countable

/-- The geometric window size of a leaf of the restriction. -/
theorem cut_size (r : K) :
    let A := TimeCut.restrict d.space (K := K.toDomain) hK
    letI := A.charts
    letI := A.manifold
    letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
    (d.restrict (K := K) hK).geometricSize r = d.geometricSize (K.inclusion hK r) := by
  intro A
  letI := A.charts
  letI := A.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  let d' := d.restrict (K := K) hK
  let s : J := K.inclusion hK r
  let e : Diffeomorph S₃ S₃ (Leaf K.toDomain (restricted t K.toDomain) r) (Leaf J.toDomain t s) ∞ :=
    leafDiffeomorph (t := t) (K := K.toDomain) (J := J.toDomain) hK r
  have he := (A.leaf_isometry d.space hK r).symm
  have hk := A.leaf_second d.space d.product hK r
  let γ := d.space.slab.slice_metric s
  let γ' := d'.space.slab.slice_metric r
  have hr : Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField (d.space.spacelike s).k) univ :=
    (d.maximal_vacuum s).k_smooth _
  have hl : d'.leafLapse r = d.leafLapse s ∘ e :=
    funext fun p => A.lapse d.space.slab.metric d.space.slab.clock p.val
  have hs : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ (Real.log ∘ d.leafLapse s) := BufferWindow.log_lapse_smooth d s
  have hv (f : Leaf J.toDomain t s → ℝ) (p : ℝ≥0∞) :
      eLpNorm (f ∘ e) p (d'.volume r) = eLpNorm f p (d.volume s) :=
    BufferWindow.norm_pull e γ' γ he f p
  have h₀ (j : ℕ) : d'.jetLength r j = d.jetLength s j ∘ e :=
    funext fun p => A.curvature_length d.space hK p.val j
  have h₁ : d'.secondLength r = d.secondLength s ∘ e :=
    funext fun p => BufferWindow.form_length e γ' γ he hk p
  have h₂ : d'.secondDerivativeLength r = d.secondDerivativeLength s ∘ e :=
    funext fun p => BufferWindow.form_derivative_length e γ' γ he hk hr p
  have h₃ : d'.logGradientLength r = d.logGradientLength s ∘ e := funext fun p => by
    have h := BufferWindow.gradient_length e γ' γ he (hs.mdifferentiable (by simp)) p
    rw [Function.comp_assoc,← hl] at h
    exact h
  have h₄ : d'.accelerationDerivativeLength r = d.accelerationDerivativeLength s ∘ e :=
    funext fun p => by
      have h := BufferWindow.gradient_derivative_length e γ' γ he hs p
      rw [Function.comp_assoc,← hl] at h
      exact h
  have h₅ : d'.lapseSecondLength r = d.lapseSecondLength s ∘ e := funext fun p => by
    refine BufferWindow.form_derivative_length e γ' γ he ?_ (d.lapseSecond_regular s) p
    funext q
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have h₆ := congrArg (fun B : BilinearField S₃ _ => B q v w) hk
    have h₇ : lapse (𝓡∂ 4) (A.metric h) (restricted t K.toDomain) q.val = lapse I h t (e q).val :=
      congrFun hl q
    exact congrArg₂ (· * ·) h₇.symm h₆
  simp only [Development.geometricSize]
  rw [h₀,h₀,h₁,h₂,h₃,h₄,h₅]
  simp only [hv]
  rfl

/-- A coefficient record on a window contained in the smaller interval is a record of the restricted
development, in the same coordinates and with the same constants. -/
theorem cut_window {Λ₀ a b : ℝ} {C : InitialCoordinates D Λ₀} {w : WindowConstants}
    (W : CoefficientWindow C d a b w) (hs : Icc a b ⊆ K.carrier) :
    let A := TimeCut.restrict d.space (K := K.toDomain) hK
    letI := A.charts
    letI := A.manifold
    letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
    CoefficientWindow C (d.restrict (K := K) hK) a b w := by
  intro A
  letI := A.charts
  letI := A.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  let d' := d.restrict (K := K) hK
  have hg : ∀ s ∈ Icc a b, LowReference.chartMetric d' C.x s = LowReference.chartMetric d C.x s :=
    fun s h => congrArg (inducedField S₃ S₃ C.x.symm)
      (A.label_metric d.space d.product hK ⟨s,hs h⟩)
  have hk : ∀ s ∈ Icc a b, LowReference.chartSecond d' C.x s = LowReference.chartSecond d C.x s :=
    fun s h => congrArg (inducedField S₃ S₃ C.x.symm)
      (A.label_second d.space d.product hK ⟨s,hs h⟩)
  have hn : ∀ s ∈ Icc a b, LowReference.chartLapse (𝓡∂ 4) (A.metric h) (restricted t K.toDomain)
      (d.product.restrict (K := K.toDomain) hK) C.x s = LowReference.chartLapse I h t F C.x s :=
    fun s h => funext fun z => A.label_lapse d.space d.product hK ⟨s,hs h⟩ (C.x.symm z)
  have key (r : K) (hr : r.val ∈ Icc a b) : Coulomb.IsSobolev (d'.datum r).metric w.C_S ∧
      Coulomb.IsRicci (d'.datum r).metric w.K ∧ Coulomb.IsExhausted (d'.datum r).metric w.C_A := by
    let s : J := K.inclusion hK r
    let e : Diffeomorph S₃ S₃ (d'.datum r).M (d.datum s).M ∞ :=
      leafDiffeomorph (t := t) (K := K.toDomain) (J := J.toDomain) hK r
    have he := (A.leaf_isometry d.space hK r).symm
    exact ⟨BufferWindow.sobolev_pull e (d'.datum r).metric (d.datum s).metric he (W.sobolev s hr),
      BufferWindow.ricci_pull e (d'.datum r).metric (d.datum s).metric he (W.ricci s hr),
      BufferWindow.exhausted_pull e (d'.datum r).metric (d.datum s).metric he (W.exhausted s hr)⟩
  exact {
    toCoefficientBounds := W.toCoefficientBounds.congr hg hn hk
    smooth := d.smooth_restrict (K := K) hK W.smooth
    admissible := W.admissible.restrict (K := K) hK
    lt := W.lt
    subset := hs
    sobolev := fun r hr => (key r hr).1
    ricci := fun r hr => (key r hr).2.1
    exhausted := fun r hr => (key r hr).2.2
    size := fun r hr => (cut_size d hK r).trans_le (W.size (K.inclusion hK r) hr) }

end Curvature.Terminal.ReferenceBuffer
