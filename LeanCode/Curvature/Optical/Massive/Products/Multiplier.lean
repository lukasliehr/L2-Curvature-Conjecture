import Curvature.Optical.Massive.Products.Multiplier.Bound
import Curvature.Optical.Massive.Products.Multiplier.Scalar

/-!
# Real and complex scalar products in the area H¹ᐟ² space

Lemma 76.14 (`st:a16-massive:products`), part (4). The real
bilinear estimate uses the norm of the whole multiplier list.
Complex scalar multiplication has the same bound after splitting
the tensor into two real copies.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Projection

open Sharp (X Cutoff)
open Sharp.Frame (Leaf)
open Sobolev (Gradient HasWeakGradient)
open Sobolev.Complexified (embed)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K : ℝ} {L : Leaf K}
    {p q : ι → ℕ} {a b : κ → ℕ}
    (R : Projection L p q) (S : Projection L a b) (C : Cutoff)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

include C

theorem multiply_unit (β : V →L[ℝ] Ambient p q →L[ℝ] Ambient a b) (hβ : ‖β‖ ≤ 1)
    {m : X → V} {g : X → Gradient 2 V}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {v : R.Pivot} (hv : R.size (1/2) v < ⊤)
    (hf : ∀ x w, w ∈ R.fibre x → β (m x) w ∈ S.fibre x) :
    ∃ z : S.Pivot, ⇑z.val =ᵐ[L.P.μ] (fun x => β (m x) (v.val x)) ∧
      S.size (1/2) z ≤ ENNReal.ofReal (productCost K (finrank ℝ V) p q a b) *
        Multiplier.size m g * R.size (1/2) v := by
  obtain ⟨z,hz,hb⟩ := R.multiply S C β hm hg hw hv hf
  have he : ‖β‖ₑ ≤ 1 := (ofReal_norm β).symm.trans_le
    ((ENNReal.ofReal_le_ofReal hβ).trans_eq ENNReal.ofReal_one)
  exact ⟨z,hz,hb.trans (mul_le_mul_left (mul_le_mul_left (mul_le_of_le_one_right' he) _) _)⟩

theorem multiply_real {m : X → ℝ} {g : X → Gradient 2 ℝ}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {v : R.Pivot} (hv : R.size (1/2) v < ⊤) :
    ∃ z : R.Pivot, ⇑z.val =ᵐ[L.P.μ] (fun x => m x • v.val x) ∧
      R.size (1/2) z ≤ ENNReal.ofReal (productCost K 1 p q p q) *
        Multiplier.size m g * R.size (1/2) v := by
  simpa only [finrank_self] using! R.multiply_unit R C _ (real_bound p q) hm hg hw hv
    (fun x _ hx => (R.fibre x).smul_mem (m x) hx)

theorem multiply_complex_real {m : X → ℂ} {g : X → Gradient 2 ℂ}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {v : R.Pivot} (hv : R.size (1/2) v < ⊤) :
    ∃ z : R.complex.Pivot, (∀ᵐ x ∂L.P.μ, join p q (z.val x) = m x • embed (v.val x)) ∧
      R.complex.size (1/2) z ≤ ENNReal.ofReal
        (productCost K 2 p q (doubled p) (doubled q)) *
          Multiplier.size m g * R.size (1/2) v := by
  obtain ⟨z,hz,hb⟩ := R.multiply_unit R.complex C _ (scalar_bound p q embed) hm hg hw hv
    (fun x _ hx => R.scalar_real_mem hx (m x))
  rw [Complex.finrank_real_complex] at hb
  refine ⟨z,?_,hb⟩
  filter_upwards [hz] with x hx
  rw [hx,scalar_apply,LinearIsometryEquiv.apply_symm_apply]

theorem multiply_complex {m : X → ℂ} {g : X → Gradient 2 ℂ}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {v : R.complex.Pivot} (hv : R.complex.size (1/2) v < ⊤) :
    ∃ z : R.complex.Pivot, (∀ᵐ x ∂L.P.μ, join p q (z.val x) = m x • join p q (v.val x)) ∧
      R.complex.size (1/2) z ≤ ENNReal.ofReal
        (productCost K 2 (doubled p) (doubled q) (doubled p) (doubled q)) *
          Multiplier.size m g * R.complex.size (1/2) v := by
  obtain ⟨z,hz,hb⟩ := R.complex.multiply_unit R.complex C _
    (scalar_bound p q (join p q).toLinearIsometry) hm hg hw hv
    (fun x _ hx => R.scalar_complex_mem hx (m x))
  rw [Complex.finrank_real_complex] at hb
  refine ⟨z,?_,hb⟩
  filter_upwards [hz] with x hx
  rw [hx,scalar_apply,LinearIsometryEquiv.apply_symm_apply]
  rfl

end Curvature.Optical.Massive.Projection
