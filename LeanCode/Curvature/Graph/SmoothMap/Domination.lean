import Curvature.Graph.SmoothMap.Norms

/-!
# Domination in the mixed chart norm

Both summands in the patch norm use the same pointwise multiplier.
Positivity of the weight lets us estimate the pair simultaneously.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}

def repr (u : P.Arrays β G) : X → G := u.val.snd

theorem repr_mem (u : P.Arrays β G) : P.Mem β 2 (repr u) :=
  Patch.mem_iff.mpr ⟨u,EventuallyEq.rfl⟩

theorem repr_measure (u : P.Arrays β G) : AEStronglyMeasurable (repr u) P.μ :=
  (Lp.memLp u.val.snd).1

theorem repr_add (u v : P.Arrays β G) : repr (u+v) =ᵐ[P.μ] repr u + repr v :=
  Lp.coeFn_add _ _

theorem repr_sub (u v : P.Arrays β G) : repr (u-v) =ᵐ[P.μ] repr u - repr v :=
  Lp.coeFn_sub _ _

theorem repr_smul (t : ℝ) (u : P.Arrays β G) : repr (t • u) =ᵐ[P.μ] t • repr u :=
  Lp.coeFn_smul _ _

theorem repr_zero (P : Patch) (β : ℝ) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    repr (0 : P.Arrays β G) =ᵐ[P.μ] 0 := Lp.coeFn_zero _ _ _

theorem repr_enorm (u : P.Arrays β G) : ‖u‖ₑ = P.size β 2 (repr u) :=
  Patch.enorm_eq u EventuallyEq.rfl

theorem clm_measurable {f : X → B →L[ℝ] G} {g : X → B}
    (hf : AEStronglyMeasurable f P.μ) (hg : AEStronglyMeasurable g P.μ) :
    AEStronglyMeasurable (fun x => f x (g x)) P.μ :=
  (show Continuous (fun t : (B →L[ℝ] G) × B => t.1 t.2) from
    continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hf.prodMk hg)

theorem weight_measurable (P : Patch) (β : ℝ) :
    AEStronglyMeasurable (fun x => P.w x ^ β) P.μ :=
  (P.smooth.continuousOn.rpow_const (fun x hx => Or.inl (P.positive x hx).ne')).aestronglyMeasurable
    P.D.isOpen.measurableSet

theorem dominated {f : X → G} {g : X → B} {c : ℝ}
    (hf : AEStronglyMeasurable f P.μ) (hg : P.Mem β 2 g)
    (hle : ∀ᵐ x ∂P.μ, ‖f x‖ ≤ c * ‖g x‖) :
    P.Mem β 2 f ∧ P.size β 2 f ≤ ENNReal.ofReal c * P.size β 2 g := by
  have hh : ∀ᵐ x ∂P.μ, ‖P.weighted β f x‖ ≤ c * ‖P.weighted β g x‖ := by
    filter_upwards [hle] with x hx
    rw [Patch.weighted,Patch.weighted,norm_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  refine ⟨⟨hg.1.of_le_mul ((weight_measurable P β).smul hf) hh,hg.2.of_le_mul hf hle⟩,?_⟩
  rw [Patch.size,Patch.size,mul_add]
  exact add_le_add (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 2)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hle 4)

theorem dominated_norm {g : X → B} {c k : ℝ} (u : P.Arrays β G)
    (hg : P.Mem β 2 g) (hk : P.size β 2 g ≤ ENNReal.ofReal k)
    (hle : ∀ᵐ x ∂P.μ, ‖repr u x‖ ≤ c * ‖g x‖) (hc : 0 ≤ c) (hk' : 0 ≤ k) :
    ‖u‖ ≤ c * k := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hk'),ofReal_norm,repr_enorm,
    ENNReal.ofReal_mul hc]
  exact (dominated (repr_measure u) hg hle).2.trans (mul_le_mul_right hk _)

theorem represented_unique {u v : P.Arrays β G}
    (he : repr u =ᵐ[P.μ] repr v) : u = v := Patch.ext he

end Curvature.Graph.SmoothMap
