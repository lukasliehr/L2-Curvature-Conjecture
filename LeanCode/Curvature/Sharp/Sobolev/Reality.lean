import Curvature.Sharp.Sobolev.Negative
import Curvature.Sharp.Sobolev.Real

/-!
# Real data at negative order

Conjugating the action on the conjugated Schwartz test reflects
the Fourier variable. Uniqueness of the resulting vector action
places the image in the fixed real Sobolev subspace.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


open Curvature.Sobolev.Complexified (embed conjugate conjugate_smul conjugate_embed memLp_embed_iff)
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : X → E}

private def conjugated (φ : 𝓢(X,ℂ)) : 𝓢(X,ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap φ

omit [FiniteDimensional ℝ E] in
theorem reflect_action (u : H s (Complexified E)) (φ : 𝓢(X,ℂ)) :
    Hs.action s (Hs.reflectStar E u) φ =
      conjugate E (Hs.action s u (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap φ)) := by
  let L (φ : 𝓢(X,ℂ)) := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) (Complexified E) φ).comp
    (Hs.action (d := 2) s)
  refine (Hs.dense_ofSchwartz s).induction_on u ?_ ?_
  · exact isClosed_eq ((L φ).continuous.comp (Hs.reflectStar E).continuous)
      ((conjugate E).continuous.comp (L (conjugated φ)).continuous)
  intro w
  rw [Hs.reflectStar_ofSchwartz,Hs.action_ofSchwartz,Hs.action_ofSchwartz]
  let K := (conjugate E).toContinuousLinearMap
  have hi : Integrable (fun x => conjugated φ x • w x) :=
    memLp_one_iff_integrable.mp ((w.memLp 2).smul ((conjugated φ).memLp 2))
  refine Eq.trans ?_ (K.integral_comp_comm hi)
  apply integral_congr_ae
  filter_upwards with x
  change φ x • conjugate E (w x) = conjugate E (conj (φ x) • w x)
  rw [conjugate_smul,starRingEnd_self_apply]

theorem negative_real (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s))) :
    negative hs (memLp_embed_iff.mpr hh) ∈ Hs.realSpace (-s) 2 E := by
  rw [Hs.mem_realSpace]
  apply action_ext
  intro φ
  rw [reflect_action,negative_action,negative_action]
  let K := (conjugate E).toContinuousLinearMap
  have hi := test_integrable hs (memLp_embed_iff.mpr hh) (conjugated φ)
  refine Eq.trans (K.integral_comp_comm hi).symm ?_
  apply integral_congr_ae
  filter_upwards with x
  change conjugate E (conj (φ x) • embed (h x)) = φ x • embed (h x)
  rw [conjugate_smul,starRingEnd_self_apply,conjugate_embed]

def negativeReal (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s))) :
    Hs.realSpace (-s) 2 E :=
  ⟨_,negative_real hs hh⟩

theorem negativeReal_norm (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s))) :
    ‖negativeReal hs hh‖ ≤ C s * (eLpNorm h (ENNReal.ofReal (q s)) volume).toReal := by
  have hb := negative_norm hs (memLp_embed_iff.mpr hh)
  have he : eLpNorm (fun x => embed (h x)) (ENNReal.ofReal (q s)) volume =
      eLpNorm h (ENNReal.ofReal (q s)) volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => embed.norm_map _)
  rw [he] at hb
  exact hb

theorem negativeReal_action (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s)))
    (φ : 𝓢(X,ℂ)) :
    Hs.action (-s) (negativeReal hs hh).val φ = ∫ x, φ x • embed (h x) :=
  negative_action hs (memLp_embed_iff.mpr hh) φ

theorem negativeReal_unique (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s))) :
    ∃! u : Hs.realSpace (-s) 2 E,
      ∀ φ : 𝓢(X,ℂ), Hs.action (-s) u.val φ = ∫ x, φ x • embed (h x) :=
  ⟨negativeReal hs hh,negativeReal_action hs hh,fun _ hu => Subtype.ext
    (action_ext fun φ => (hu φ).trans (negativeReal_action hs hh φ).symm)⟩

theorem negativeReal_action_real (hs : s ∈ Ioo (0:ℝ) 1)
    (hh : MemLp h (ENNReal.ofReal (q s))) (φ : 𝓢(X,ℝ)) :
    Hs.action (-s) (negativeReal hs hh).val (SchwartzMap.postcompCLM Complex.ofRealCLM φ) =
      embed (∫ x, φ x • h x) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : ENNReal.HolderConjugate (ENNReal.ofReal (p s)) (ENNReal.ofReal (q s)) :=
    (dual_exponents hs).ennrealOfReal
  have hi : Integrable (fun x => φ x • h x) :=
    memLp_one_iff_integrable.mp (hh.smul (φ.memLp (ENNReal.ofReal (p s))))
  rw [negativeReal_action]
  refine Eq.trans ?_ (embed.toContinuousLinearMap.integral_comp_comm hi)
  apply integral_congr_ae
  filter_upwards with x
  change (↑(φ x) : ℂ) • embed (h x) = embed (φ x • h x)
  rw [Complex.coe_smul,map_smul]

end Curvature.Sharp.PlaneSobolev
