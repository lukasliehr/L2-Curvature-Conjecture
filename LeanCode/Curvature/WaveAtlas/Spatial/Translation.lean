import Curvature.Weighted.Products.Basic
import Curvature.Sobolev.Three

/-!
# Translating weak Cartesian derivatives

Lemma 132.18 (`st:fd203-3:spatial`). Ambient representatives may
differ outside the coordinate domains. Translate the classical
germs, then compare the weak representatives almost everywhere
for the original measures. The integrals can be infinite.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.WaveAtlas.Spatial

open Weighted
open Sobolev (classicalGradient Gradient directional coordinateDirections axis)
open Mixed (unitIndex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Region} {p : X} {f g : X → E}

theorem translated_smooth (hf : ContDiffOn ℝ ∞ f V)
    (hp : MapsTo (fun x => x+p) U V) (he : ∀ x ∈ U, g x = f (x+p)) :
    ContDiffOn ℝ ∞ g U :=
  (hf.comp (contDiffOn_id.add contDiffOn_const) hp).congr he

theorem gradient_const (f : X → E) (c : E) :
    classicalGradient (fun x => f x-c) = classicalGradient f := by
  funext x
  rw [classicalGradient,classicalGradient,fderiv_sub_const]

theorem gradient_translate (p : X) (f : X → E) :
    classicalGradient (fun x => f (x+p)) = fun x => classicalGradient f (x+p) := by
  funext x
  rw [classicalGradient,classicalGradient,fderiv_comp_add_right]

theorem translated_directions (p : X) (vs : List X) (f : X → E) :
    directional vs (fun x => f (x+p)) = fun x => directional vs f (x+p) := by
  induction vs with
  | nil => rfl
  | cons v l ih =>
    funext x
    rw [directional,ih]
    dsimp only
    rw [fderiv_comp_add_right]
    rfl

variable [FiniteDimensional ℝ E]

theorem derivative_formula (hf : ContDiffOn ℝ ∞ f V) (α : Index) :
    derivative V α f =ᵐ[vol V] directional (coordinateDirections α) f := by
  letI := FiniteDimensional.complete ℝ E
  exact derivative_unique (Sobolev.classical_weak
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (degree α))) α le_rfl).1

theorem translated_derivative (hf : ContDiffOn ℝ ∞ f V)
    (hp : MapsTo (fun x => x+p) U V) (he : ∀ x ∈ U, g x = f (x+p)) (α : Index) :
    derivative U α g =ᵐ[vol U] fun x => derivative V α f (x+p) := by
  have hm := (measurePreserving_add_right volume p).restrict_preimage V.isOpen.measurableSet
  have hu := Measure.restrict_mono_set (volume : Measure X)
    (show (U : Set X) ⊆ (fun x => x+p) ⁻¹' V from hp)
  have ht := (hm.quasiMeasurePreserving.ae_eq_comp
    (derivative_formula hf α)).filter_mono (ae_mono hu)
  refine (derivative_formula (translated_smooth hf hp he) α).trans (EventuallyEq.trans ?_ ht.symm)
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  have hg : g =ᶠ[𝓝 x] fun y => f (y+p) := eventually_of_mem (U.isOpen.mem_nhds hx) he
  rw [(Sobolev.directional_congr hg (coordinateDirections α)).eq_of_nhds,translated_directions]
  rfl

theorem translate_integral (hf : ContDiffOn ℝ ∞ f V)
    (hp : MapsTo (fun x => x+p) U V) (he : ∀ x ∈ U, g x = f (x+p)) (α : Index) :
    (∫⁻ x in (U : Set X), ‖derivative U α g x‖ₑ^2) =
      (∫⁻ y in ((fun x => x+p) '' (U : Set X)), ‖derivative V α f y‖ₑ^2) ∧
    (∫⁻ y in ((fun x => x+p) '' (U : Set X)), ‖derivative V α f y‖ₑ^2) ≤
      ∫⁻ y in (V : Set X), ‖derivative V α f y‖ₑ^2 := by
  refine ⟨?_,lintegral_mono_set hp.image_subset⟩
  have hb : MeasurableEmbedding (fun x => x+p) := (Homeomorph.addRight p).measurableEmbedding
  have h := (measurePreserving_add_right volume p).restrict_image_emb hb (U : Set X)
  rw [← h.map_eq,hb.lintegral_map]
  exact lintegral_congr_ae ((translated_derivative hf hp he α).mono
    fun _ h => congrArg (fun y => ‖y‖ₑ^2) h)

theorem translate (hf : ContDiffOn ℝ ∞ f V) (hp : MapsTo (fun x => x+p) U V)
    (he : ∀ x ∈ U, g x = f (x+p)) (m : ℕ) :
    unweightedNorm U m g ≤ unweightedNorm V m f := by
  apply le_of_sq_eNorm
  rw [unweightedNorm_sq,unweightedNorm_sq,unweightedSq_eq_integral,unweightedSq_eq_integral]
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨hh,hb⟩ := translate_integral hf hp he α.val
  exact hh.trans_le hb

theorem translate_weighted (hf : ContDiffOn ℝ ∞ f V) (hs : (U : Set X) ⊆ V)
    (he : EqOn g f U) (m : ℕ) (δ : ℝ) :
    weightedNorm U m δ g ≤ weightedNorm V m δ f := by
  have hp : MapsTo (fun x => x+(0:X)) U V := fun x hx => by simpa only [add_zero] using hs hx
  have hh : ∀ x ∈ U, g x = f (x+0) := fun x hx => by rw [he hx,add_zero]
  apply le_of_sq_eNorm
  rw [weightedNorm_sq,weightedNorm_sq,normSq,normSq]
  refine Finset.sum_le_sum fun α _ => pow_le_pow_left₀ zero_le ?_ 2
  have h : weightedPartial U δ α.val g =ᵐ[vol U] weightedPartial V δ α.val f := by
    filter_upwards [translated_derivative hf hp hh α.val] with x hx
    rw [weightedPartial,weightedPartial,hx,add_zero]
  exact (eLpNorm_congr_ae h).trans_le
    (eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl))

end Curvature.WaveAtlas.Spatial
