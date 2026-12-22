import Curvature.Optical.Massive.Arrays
import Curvature.Optical.Massive.Sobolev.Restricted
import Curvature.Optical.Massive.Leaf

/-!
# Multiplication in the restricted H¹ᐟ² graph

Part (4) of `st:a16-massive:products`. Move the input to the
entire real list, apply the Euclidean bilinear estimate, then use
the output fibre condition to recover the actual product in the
restricted area pivot. The constants use only the ambient orders.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X Cutoff)
open Sharp.Frame (Leaf)
open Sobolev (Gradient HasWeakGradient Hs)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K : ℝ} {L : Leaf K}
    {p q : ι → ℕ} {a b : κ → ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {m : X → V} {g : X → Gradient 2 V}

def productCost (K : ℝ) (n : ℕ) (p q : ι → ℕ) (a b : κ → ℕ) :=
  bound K a b (1/2) * Arrays.cost n (finrank ℝ (Ambient p q)) * bound K p q (1/2)

theorem productCost_one (K : ℝ) (n : ℕ) (p q : ι → ℕ) (a b : κ → ℕ) :
    1 ≤ productCost K n p q a b :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le bound_ge (Arrays.cost_bounds _ _).1) bound_ge

namespace Projection

variable (R : Projection L p q) (S : Projection L a b)

theorem forward_half {v : R.Pivot} (hv : R.size (1/2) v < ⊤) :
    Arrays.Bound (1/2) v.val (bound K p q (1/2) * (R.size (1/2) v).toReal) := by
  have hb : 0 ≤ bound K p q (1/2) := zero_le_one.trans bound_ge
  refine Arrays.Bound.of_size (by norm_num) (by positivity) (R.forward v)
    (R.forward_ae v) ?_
  rw [ENNReal.ofReal_mul hb,ENNReal.ofReal_toReal hv.ne]
  exact R.forward_size (by norm_num) v

theorem back_half {w : X → Ambient a b} {B : ℝ} (hw : Arrays.Bound (1/2) w B)
    (hf : ∀ᵐ x ∂volume, w x ∈ S.fibre x) :
    ∃ z : S.Pivot, ⇑z.val =ᵐ[L.P.μ] w ∧
      S.size (1/2) z ≤ ENNReal.ofReal (bound K a b (1/2) * B) := by
  obtain ⟨ha,u,hu,he⟩ := hw
  let v := Hs.realPhysical ha u
  refine ⟨S.back v,L.P.ae_iff.mpr ?_,?_⟩
  · refine (S.forward_ae (S.back v)).symm.trans ((S.forward_back v).trans ?_)
    filter_upwards [he,hf] with x hx h'
    change S.P x (Hs.realPhysical ha u x) = w x
    rw [hx,S.mem.mp h']
  · refine (S.back_size (by norm_num) v).trans ?_
    rw [ENNReal.ofReal_mul (zero_le_one.trans bound_ge),Sharp.Euclidean.realSize_physical ha u,
      ← ofReal_norm]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hu) _

/-- It is enough that the actual product satisfy the fibre constraint
almost everywhere. -/
theorem multiply_ae (C : Cutoff) (β : V →L[ℝ] Ambient p q →L[ℝ] Ambient a b)
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {v : R.Pivot} (hv : R.size (1/2) v < ⊤)
    (hf : ∀ᵐ x ∂volume, β (m x) (v.val x) ∈ S.fibre x) :
    ∃ z : S.Pivot, ⇑z.val =ᵐ[L.P.μ] (fun x => β (m x) (v.val x)) ∧
      S.size (1/2) z ≤ ENNReal.ofReal (productCost K (finrank ℝ V) p q a b) * ‖β‖ₑ *
        Multiplier.size m g * R.size (1/2) v := by
  obtain ⟨z,hz,hb⟩ := S.back_half (Arrays.half_product C β hm hg hw (R.forward_half hv)) hf
  refine ⟨z,hz,hb.trans_eq ?_⟩
  have hi : 0 ≤ bound K p q (1/2) := zero_le_one.trans bound_ge
  have ho : 0 ≤ bound K a b (1/2) := zero_le_one.trans bound_ge
  have hc : 0 ≤ Arrays.cost (finrank ℝ V) (finrank ℝ (Ambient p q)) :=
    zero_le_one.trans (Arrays.cost_bounds _ _).1
  rw [productCost,← ofReal_norm]
  simp only [ENNReal.ofReal_mul (show 0 ≤ bound K a b (1/2) from ho),
    ENNReal.ofReal_mul hi,ENNReal.ofReal_mul hc,ENNReal.ofReal_mul (mul_nonneg ho hc),
    ENNReal.ofReal_mul (mul_nonneg hc (norm_nonneg β)),ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg hc (norm_nonneg β)) (ENNReal.toReal_nonneg (a := Multiplier.size m g))),
    ENNReal.ofReal_toReal (Multiplier.finite_size hm hg).ne,ENNReal.ofReal_toReal hv.ne]
  ac_rfl

theorem multiply (C : Cutoff) (β : V →L[ℝ] Ambient p q →L[ℝ] Ambient a b)
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {v : R.Pivot} (hv : R.size (1/2) v < ⊤)
    (hf : ∀ x w, w ∈ R.fibre x → β (m x) w ∈ S.fibre x) :
    ∃ z : S.Pivot, ⇑z.val =ᵐ[L.P.μ] (fun x => β (m x) (v.val x)) ∧
      S.size (1/2) z ≤ ENNReal.ofReal (productCost K (finrank ℝ V) p q a b) * ‖β‖ₑ *
        Multiplier.size m g * R.size (1/2) v :=
  R.multiply_ae S C β hm hg hw hv ((L.P.ae_iff.mp ((R.pivot_iff _).mp v.property)).mono
    fun x hx => hf x _ hx)

end Projection
end Curvature.Optical.Massive
