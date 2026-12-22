import Curvature.Optical.Massive.Arrays.Product
import Curvature.Optical.Massive.Multiplier.Sobolev

/-!
# Multipliers with vector-valued coefficients

Each fixed real coordinate has weak derivative equal to the same
coordinate of the vector-valued weak derivative. Both the essential
supremum and the gradient norm decrease under this operation.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions Real
noncomputable section

namespace Curvature.Optical.Massive.Arrays

open Sharp (X Cutoff)
open Sharp.ProductEnvelope (RealH)
open Sobolev (Hs L2Class)
open Sobolev.VectorDistribution (complexInjection realInjection L1Loc Test embedTest
  evaluate schwartz complexInjection_apply realInjection_apply)
open Initial.ForcedStrip (Norms.Represents)
open Optical.CutTrace (size)

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] {a b d B C : ℝ}

set_option maxHeartbeats 600000

open Sobolev (Gradient HasWeakGradient)
open Multiplier (real_product cost cost_pos finite_size)

variable {m : X → V} {g : X → Gradient 2 V}

def proj (e : OrthonormalBasis ι ℝ V) (i : ι) : V →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp e.repr.toContinuousLinearEquiv.toContinuousLinearMap

def dproj (e : OrthonormalBasis ι ℝ V) (i : ι) (g : X → Gradient 2 V) (x : X) :
    Gradient 2 ℝ := WithLp.toLp 2 (fun j => proj e i (g x j))

omit [FiniteDimensional ℝ V] in
theorem proj_bound (e : OrthonormalBasis ι ℝ V) (i : ι) (v : V) :
    ‖proj e i v‖ ≤ ‖v‖ :=
  (PiLp.norm_apply_le (e.repr v) i).trans_eq (e.repr.norm_map v)

omit [FiniteDimensional ℝ V] in
theorem dproj_bound (e : OrthonormalBasis ι ℝ V) (i : ι) (g : X → Gradient 2 V) (x : X) :
    ‖dproj e i g x‖ ≤ ‖g x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
  exact Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (proj_bound e i _) 2

theorem scalar_multiplier (C₀ : Cutoff) (e : OrthonormalBasis ι ℝ V) (i : ι)
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {f : X → ℝ} (hf : Bound (1/2) f B) :
    Bound (1/2) (fun x => e.repr (m x) i * f x) (cost * (Multiplier.size m g).toReal * B) := by
  let L := proj e i
  have hm' : MemLp (L ∘ m) ⊤ volume := L.comp_memLp' hm
  have hg' : MemLp (dproj e i g) 2 volume :=
    memLp_piLp_iff.mpr fun j => L.comp_memLp' (hg.eval_piLp j)
  have hw' : HasWeakGradient ⊤ (L ∘ m) (dproj e i g) :=
    ⟨L.locallyIntegrableOn_comp hw.1,fun j => (hw.2 j).postcomp L⟩
  have hc : Multiplier.size (L ∘ m) (dproj e i g) ≤ Multiplier.size m g :=
    add_le_add (eLpNorm_mono fun _ => proj_bound e i _) (eLpNorm_mono (dproj_bound e i g))
  obtain ⟨_,u,hu,he⟩ := hf
  obtain ⟨v,hv,hn⟩ := real_product C₀ hm' hg' hw' u
  refine ⟨Multiplier.half_nonneg,v,?_,hv.trans ((EventuallyEq.rfl : (proj e i ∘ m) =ᵐ[volume] (proj e i ∘ m)).mul he)⟩
  have hh := ENNReal.toReal_mono (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := cost)) (finite_size hm' hg')) (enorm_lt_top (x := u))).ne hn
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal cost_pos.le,toReal_enorm] at hh
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (finite_size hm hg).ne hc) cost_pos.le) hu (norm_nonneg _)
    (mul_nonneg cost_pos.le ENNReal.toReal_nonneg))

theorem multiplier (C₀ : Cutoff) (β : V →L[ℝ] W →L[ℝ] E)
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {v : X → W} (hv : Bound (1/2) v B) :
    Bound (1/2) (fun x => β (m x) (v x))
      ((finrank ℝ V * finrank ℝ W * cost) * ‖β‖ * (Multiplier.size m g).toReal * B) := by
  let e := stdOrthonormalBasis ℝ V
  let w := stdOrthonormalBasis ℝ W
  have h := sum_products e w β (u := m) (v := v) (d := 1/2) (by norm_num)
    (fun i j => scalar_multiplier C₀ e i hm hg hw (hv.scalar w j))
    (mul_nonneg (mul_nonneg cost_pos.le ENNReal.toReal_nonneg) hv.nonneg)
  exact h.mono (by rw [Fintype.card_fin,Fintype.card_fin]; exact le_of_eq (by ring))

end Curvature.Optical.Massive.Arrays
