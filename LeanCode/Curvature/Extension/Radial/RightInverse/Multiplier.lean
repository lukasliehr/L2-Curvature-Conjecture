import Curvature.Extension.Radial.RightInverse.Translate
import Curvature.Extension.Radial.RightInverse.Source
import Curvature.Extension.Classical.Pairs

/-!
# Multiplication by a translated partition

A bounded continuous scalar multiplier acts on the exact `p`-weighted
source space with operator norm at most its uniform norm. This is a
bounded bilinear operation, so the translation estimates transfer to
each source component in operator norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace Curvature.Extension.Radial

open Weighted Classical Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem multiplier_member (b : X →ᵇ ℝ) (u : Z E) :
    MemLp (fun x => p x • b x • u.repr x) 2 volume := by
  refine (zMem u).of_le_mul (c := ‖b‖)
    (p_continuous.aestronglyMeasurable.smul
      (b.continuous.aestronglyMeasurable.smul (zRepr_measurable u))) ?_
  filter_upwards with x
  rw [smul_comm, norm_smul]
  exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _)

def multiply (b : X →ᵇ ℝ) (u : Z E) : Z E := source (f := fun x => b x • u.repr x)
  (multiplier_member b u)

theorem multiply_repr (b : X →ᵇ ℝ) (u : Z E) :
    (multiply b u).repr =ᵐ[volume] fun x => b x • u.repr x :=
  source_repr _

theorem multiply_norm (b : X →ᵇ ℝ) (u : Z E) : ‖multiply b u‖ ≤ ‖b‖ * ‖u‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
    zNorm u, multiply, source_norm]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
  filter_upwards with x
  rw [smul_comm, norm_smul]
  exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _)

private theorem multiply_repr_top (b : X →ᵇ ℝ) (u : Z E) :
    (multiply b u).repr =ᵐ[vol ⊤] fun x => b x • u.repr x :=
  ae_restrict_of_ae (multiply_repr b u)

/-- The bilinear multiplier acting in the correct weighted Hilbert space. -/
def multiplyCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    (X →ᵇ ℝ) →L[ℝ] Z E →L[ℝ] Z E := by
  let L : (X →ᵇ ℝ) →ₗ[ℝ] Z E →ₗ[ℝ] Z E :=
    { toFun := fun b =>
        { toFun := multiply b
          map_add' := by
            intro u v
            apply Space.ext
            have H := Space.repr_add (multiply b u) (multiply b v)
            have G := Space.repr_add u v
            filter_upwards [multiply_repr_top b (u + v), multiply_repr_top b u, multiply_repr_top b v, H, G]
              with x ha hu hv he hf
            rw [ha, he, hf, Pi.add_apply, Pi.add_apply, hu, hv, smul_add]
          map_smul' := by
            intro c u
            rw [RingHom.id_apply]
            apply Space.ext
            have H := Space.repr_smul c (multiply b u)
            have G := Space.repr_smul c u
            filter_upwards [multiply_repr_top b (c • u), multiply_repr_top b u, H, G] with x ha hu he hf
            rw [ha, he, hf, Pi.smul_apply, Pi.smul_apply, hu, smul_comm] }
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro u
        change multiply (a + b) u = multiply a u + multiply b u
        apply Space.ext
        have H := Space.repr_add (multiply a u) (multiply b u)
        filter_upwards [multiply_repr_top (a + b) u, multiply_repr_top a u, multiply_repr_top b u, H]
          with x ha hu hv he
        rw [ha, he, Pi.add_apply, hu, hv, BoundedContinuousFunction.add_apply, add_smul]
      map_smul' := by
        intro c b
        apply LinearMap.ext
        intro u
        change multiply (c • b) u = c • multiply b u
        apply Space.ext
        have H := Space.repr_smul c (multiply b u)
        filter_upwards [multiply_repr_top (c • b) u, multiply_repr_top b u, H] with x ha hu he
        rw [ha, he, Pi.smul_apply, hu, BoundedContinuousFunction.smul_apply, smul_eq_mul,
          mul_smul] }
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := X →ᵇ ℝ) (F := Z E) (G := Z E) L 1 fun b u => ?_
  rw [one_mul]
  exact multiply_norm b u

theorem multiplyCLM_repr (b : X →ᵇ ℝ) (u : Z E) :
    (multiplyCLM E b u).repr =ᵐ[volume] fun x => b x • u.repr x :=
  multiply_repr b u

theorem multiplyCLM_bound (b : X →ᵇ ℝ) : ‖multiplyCLM E b‖ ≤ ‖b‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (multiply_norm b)

def cutoffOp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (χ : Transition) (d : Dir) : X → Z E →L[ℝ] Z E := multiplyCLM E ∘ shifted χ d

theorem cutoffOp_repr (χ : Transition) (d : Dir) (h : X) (u : Z E) :
    (cutoffOp E χ d h u).repr =ᵐ[volume] fun x => theta χ d (x + h) • u.repr x :=
  multiply_repr _ _

theorem cutoffOp_bound (χ : Transition) (d : Dir) (h : X) : ‖cutoffOp E χ d h‖ ≤ 1 := by
  refine (multiplyCLM_bound _).trans (BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_)
  intro x
  have ht := theta_range χ d (x + h)
  rw [shifted_apply, Real.norm_of_nonneg ht.1]
  exact ht.2

theorem bounded_postcomp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → F}
    (L : F →L[ℝ] G) (hf : ContDiff ℝ ∞ f) (hb : BoundedJets f univ) :
    BoundedJets (L ∘ f) univ := by
  obtain ⟨A, hA⟩ := hb
  refine ⟨fun n => ‖L‖ * A n, fun n x hx => ?_⟩
  rw [L.iteratedFDeriv_comp_left hf.contDiffAt
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hA n x hx) (norm_nonneg _))

theorem cutoffOp_smooth (χ : Transition) (d : Dir) :
    ContDiff ℝ ∞ (cutoffOp E χ d) :=
  ContDiff.comp (F := X →ᵇ ℝ) (G := Z E →L[ℝ] Z E) (g := multiplyCLM E)
    (ContinuousLinearMap.contDiff _) (shifted_smooth χ d)

theorem cutoffOp_bounded (χ : Transition) (d : Dir) :
    BoundedJets (cutoffOp E χ d) univ := by
  obtain ⟨A, hA⟩ := shifted_uniform χ
  refine ⟨A, fun n h _ => ?_⟩
  have he := ContinuousLinearMap.iteratedFDeriv_comp_left (G := Z E →L[ℝ] Z E) (multiplyCLM E)
    ((shifted_smooth χ d).contDiffAt (x := h)) (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  change iteratedFDeriv ℝ n (cutoffOp E χ d) h = _ at he
  rw [he]
  apply ContinuousMultilinearMap.opNorm_le_bound (hA n).1.le
  intro v
  refine (multiplyCLM_bound (E := E) (iteratedFDeriv ℝ n (shifted χ d) h v)).trans ?_
  exact ((iteratedFDeriv ℝ n (shifted χ d) h).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hA n).2 d h) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

theorem cutoffOp_iterated (χ : Transition) (d : Dir) (h : X) {n : ℕ} (v : Fin n → X)
    (u : Z E) :
    (iteratedFDeriv ℝ n (cutoffOp E χ d) h v u).repr =ᵐ[volume]
      fun x => iteratedFDeriv ℝ n (theta χ d) (x + h) v • u.repr x := by
  have he := ContinuousLinearMap.iteratedFDeriv_comp_left (G := Z E →L[ℝ] Z E) (multiplyCLM E)
    ((shifted_smooth χ d).contDiffAt (x := h)) (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  change iteratedFDeriv ℝ n (cutoffOp E χ d) h = _ at he
  rw [he]
  simpa only [shifted_iterated] using!
    multiplyCLM_repr (iteratedFDeriv ℝ n (shifted χ d) h v) u

end Curvature.Extension.Radial
