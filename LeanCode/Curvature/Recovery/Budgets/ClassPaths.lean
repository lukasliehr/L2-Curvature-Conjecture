import Curvature.LowReference.Normalized
import Curvature.ProductSlab.Completed.Joint
import Curvature.Restart.Completed.Spaces.Graph

/-!
# Completed paths of the class `𝒩`

For Lemma `st:fd179-1:domains`. A complex field in `𝒩` on a closed interval is a continuous path in
`Ḣ¹(dx)`, and its second spatial derivatives form a continuous path in `L²(dx)`. Hence a pair of
such fields is a continuous path in the coordinate graph `E_*` of `st:restart:completed-wave:spaces`
at every weight `0 < η ≤ 1`, and one such field defines a class in `L²(dt;Ḣ¹)`. The classes are
represented in `L⁶(dx)` by the given fields. For a real field this is the same field with zero
imaginary part.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.LowReference

open Bel (ChartPoint ChartSmooth)
open Harmonic (X)
open ProductSlab (HomForcing stripTime)
open Restart.Completed (Graph Hessians HomOne IsHessian gradientL gradientL_apply)
open Sobolev (Gradient HasWeakDeriv HasWeakGradient axis classicalGradient)
open Sobolev.Homogeneous (DotH1 equivalence exists_preimage toCompletion)

variable {s b : ℝ}

/-- A real field in `𝒩` as a complex field with zero imaginary part. -/
theorem ClassN.complex {f : ChartPoint → ℝ} (hf : ClassN s b f) :
    ClassN s b fun z => (f z : ℂ) := hf.linear Complex.ofRealCLM

/-- A field in `ℋ` is a continuous path in `L²(dx)`. -/
theorem ClassH.square_map {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hsb : s < b) {g : ChartPoint → V} (hg : ClassH s b g) :
    ∃ F : C(Icc s b, Lp V 2 (volume : Measure X)), ∀ t, F t =ᵐ[volume] fun x => g (t,x) := by
  haveI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  obtain ⟨F,hF,he⟩ := hg.continuous hsb 2 le_rfl
  exact ⟨⟨_,continuousOn_iff_continuous_restrict.mp hF⟩,fun t => he t t.2⟩

/-- A smooth function in `L⁶(dx)` with square integrable gradient as an element of `Ḣ¹(dx)`. -/
theorem exists_homogeneous {v : X → ℂ} (hv : ContDiff ℝ ∞ v) (h₆ : MemLp v 6 volume)
    {g : Lp (Gradient 3 ℂ) 2 (volume : Measure X)} (hg : g =ᵐ[volume] classicalGradient v) :
    ∃ u : HomOne, u.value =ᵐ[volume] v ∧ gradientL u = g := by
  have hw : HasWeakGradient ⊤ (h₆.toLp v) g := by
    have h := classical_gradient (hv.of_le (by simp) : ContDiff ℝ 1 v)
    have hv' := ae_restrict_of_ae (s := ((⊤ : TopologicalSpace.Opens X) : Set X))
      h₆.coeFn_toLp.symm
    refine ⟨h.1.congr hv',fun j => (h.2 j).congr hv' (ae_restrict_of_ae ?_)⟩
    filter_upwards [hg] with x hx
    rw [hx]
  obtain ⟨x,hx,hx'⟩ := exists_preimage ℂ (h₆.toLp v) g hw
  refine ⟨equivalence ℂ ℂ x,?_,?_⟩
  · rw [DotH1.value_equivalence,hx]
    exact h₆.coeFn_toLp
  · have h : toCompletion ℂ ℂ (equivalence ℂ ℂ x) = x :=
      (equivalence ℂ ℂ).symm_apply_apply x
    rw [gradientL_apply]
    exact (congrArg Subtype.val h).trans hx'

/-- A field in `𝒩` is a continuous path in `Ḣ¹(dx)` with continuous second derivatives. -/
theorem ClassN.homogeneous_map (hsb : s < b) {f : ChartPoint → ℂ} (hf : ClassN s b f) :
    ∃ (u : C(Icc s b, HomOne)) (H : C(Icc s b, Hessians)),
      (∀ t, (u t).value =ᵐ[volume] fun x => f (t,x)) ∧ ∀ t, IsHessian (u t) (H t) := by
  obtain ⟨g,hg⟩ := hf.gradient.square_map hsb
  obtain ⟨H,hH⟩ := (hf.gradient.gradient hsb).square_map hsb
  choose u hu hug using fun t : Icc s b =>
    exists_homogeneous (slice_smooth hf.bounded.smooth t.2) (hf.six t t.2) (hg t)
  refine ⟨⟨u,gradientL.isometry.isUniformInducing.isInducing.continuous_iff.mpr ?_⟩,H,hu,
    fun t i j => ?_⟩
  · exact (funext hug : gradientL ∘ u = g) ▸ g.continuous
  · have h := (classical_gradient
      ((slice_smooth hf.gradient.smooth t.2).of_le (by simp) : ContDiff ℝ 1 _)).2 i
    refine (h.postcomp ((PiLp.proj 2 (fun _ : Fin 3 => ℂ) j : Gradient 3 ℂ →L[ℝ] ℂ))).congr
      (ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
    · have he : (u t).gradient = g t := hug t
      filter_upwards [hg t] with x hx
      change spaceGradient f (t,x) j = (u t).gradient x j
      rw [he,hx]
    · filter_upwards [hH t] with x hx
      change spaceGradient (spaceGradient f) (t,x) i j = H t x i j
      rw [hx]

/-- A pair of fields in `𝒩` is a continuous path in the coordinate graph at every weight. -/
theorem ClassN.graph_map (hsb : s < b) {f w : ChartPoint → ℂ} (hf : ClassN s b f)
    (hw : ClassN s b w) (η : Ioc (0:ℝ) 1) : ∃ y : C(Icc s b, Graph η), ∀ t,
      (Graph.position (y t)).value =ᵐ[volume] (fun x => f (t,x)) ∧
        (Graph.velocity (y t)).value =ᵐ[volume] fun x => w (t,x) := by
  obtain ⟨u,H,hu,hH⟩ := hf.homogeneous_map hsb
  obtain ⟨v,-,hv,-⟩ := hw.homogeneous_map hsb
  refine ⟨⟨fun t => Graph.mk (u t) (v t) (H t) (hH t),continuous_induced_rng.mpr ?_⟩,
    fun t => ⟨?_,hv t⟩⟩
  · exact (WithLp.prod_continuous_toLp 1 Hessians (WithLp 1 (HomOne × HomOne))).comp
      (H.continuous.prodMk ((WithLp.prod_continuous_toLp 1 HomOne HomOne).comp
        (v.continuous.prodMk (u.continuous.const_smul ((η:ℝ):ℂ)))))
  · change (Graph.position (Graph.mk (u t) (v t) (H t) (hH t) : Graph η)).value =ᵐ[volume] _
    rw [Graph.position_mk]
    exact hu t

/-- A field in `𝒩` defines a strongly measurable class in `L²(dt;Ḣ¹)`. -/
theorem ClassN.exists_forcing (hsb : s < b) {f : ChartPoint → ℂ} (hf : ClassN s b f) :
    ∃ F : HomForcing s b, ∀ᵐ t ∂stripTime s b, (F t).value =ᵐ[volume] fun x => f (t,x) := by
  obtain ⟨u,-,hu,-⟩ := hf.homogeneous_map hsb
  have hm : MemLp (IccExtend hsb.le u) 2 (stripTime s b) :=
    MemLp.of_bound u.continuous.Icc_extend'.aestronglyMeasurable ‖u‖
      (.of_forall fun t => u.norm_coe_le_norm _)
  refine ⟨hm.toLp,?_⟩
  filter_upwards [hm.coeFn_toLp,ae_restrict_mem measurableSet_Icc] with t h₁ h₂
  rw [h₁,IccExtend_of_mem hsb.le u h₂]
  exact hu ⟨t,h₂⟩

end Curvature.LowReference
