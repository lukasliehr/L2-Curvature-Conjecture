import Curvature.Einstein.State.Basic
import Mathlib.MeasureTheory.Function.Holder

/-!
# Products of bounded paths and square-integrable paths

For `st:fd029-3:jet-products`, use the actual L∞ and L² classes on
Lebesgue space and a bounded bilinear map acting on the two fibres.
Time regularity follows from composition with the bounded bilinear
operator on these spaces. The interval may have either time face.
-/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology ENNReal
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (L2Class)

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- View bounded continuous fields as L∞ classes on the entire
Euclidean space, without a finite volume assumption. -/
def boundedClass : (Domain →ᵇ E) →L[ℝ] Lp E ⊤ (volume : Measure Domain) := by
  let L : (Domain →ᵇ E) →ₗ[ℝ] Lp E ⊤ (volume : Measure Domain) :=
    { toFun := fun f => f.memLp_top.toLp f
      map_add' := fun f g => f.memLp_top.toLp_add g.memLp_top
      map_smul' := fun c f => f.memLp_top.toLp_const_smul c }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  have he : (L f : Domain → E) =ᵐ[volume] f := f.memLp_top.coeFn_toLp
  rw [Lp.norm_def,eLpNorm_exponent_top]
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg f)
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [he] with x hx
  rw [hx]
  exact f.norm_coe_le_norm x

theorem boundedClass_ae (f : Domain →ᵇ E) :
    (boundedClass f : Domain → E) =ᵐ[volume] f :=
  (f.memLp_top (μ := volume)).coeFn_toLp

def productL2 (B : E →L[ℝ] F →L[ℝ] V) :
    (Domain →ᵇ E) →L[ℝ] L2Class 3 F →L[ℝ] L2Class 3 V :=
  (B.holderL volume ⊤ 2 2).comp boundedClass

theorem productL2_ae (B : E →L[ℝ] F →L[ℝ] V) (f : Domain →ᵇ E) (g : L2Class 3 F) :
    (productL2 B f g : Domain → V) =ᵐ[volume] fun x => B (f x) (g x) := by
  refine (B.coeFn_holder (r := 2) (boundedClass f) g).trans ?_
  filter_upwards [boundedClass_ae f] with x hx
  rw [hx]

namespace L2Path

variable {I : Set ℝ} {k : ℕ∞} {u w : Field F} {a : Field E}

theorem congr (hu : L2Path I k u) (he : ∀ t ∈ I, ∀ x, u t x = w t x) :
    L2Path I k w := by
  obtain ⟨U,hU,hu⟩ := hu
  exact ⟨U,hU,fun t ht => (hu t ht).trans (Eventually.of_forall (he t ht))⟩

theorem smul (hu : L2Path I k u) (n : ℕ) :
    L2Path I k (fun t x => n • u t x) := by
  obtain ⟨U,hU,hu⟩ := hu
  refine ⟨fun t => (n:ℝ) • U t,hU.const_smul _,fun t ht => ?_⟩
  filter_upwards [Lp.coeFn_smul (n:ℝ) (U t),hu t ht] with x hx hx'
  rw [hx,Pi.smul_apply,hx',Nat.cast_smul_eq_nsmul]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Field V}
    (h : ∀ i ∈ s, L2Path I k (f i)) :
    L2Path I k (fun t x => ∑ i ∈ s, f i t x) := by
  unfold L2Path at h
  choose! U hU hu using h
  refine ⟨fun t => ∑ i ∈ s, U i t,ContDiffOn.sum hU,fun t ht => ?_⟩
  have he : ∀ᵐ x ∂volume, ∀ i ∈ s, U i t x = f i t x :=
    s.eventually_all.mpr fun i hi => hu i hi t ht
  filter_upwards [Lp.coeFn_finsetSum s (fun i => U i t),he] with x hx he'
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl he'

theorem bilinear (hu : L2Path I k u) (B : E →L[ℝ] F →L[ℝ] V) (ha : BCPath I k a) :
    L2Path I k (fun t x => B (a t x) (u t x)) := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨U,hU,hu⟩ := hu
  refine ⟨fun t => productL2 B (A t) (U t),
    ((productL2 B).contDiff.comp_contDiffOn hA).clm_apply hU,fun t ht => ?_⟩
  filter_upwards [productL2_ae B (A t) (U t),hu t ht] with x hx he
  rw [hx,ha t ht,he]

end L2Path
end Curvature.Einstein.Iteration
