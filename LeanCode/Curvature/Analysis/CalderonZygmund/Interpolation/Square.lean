import Curvature.Analysis.CalderonZygmund.Interpolation.HalfSpace

/-!
# The quadratic identity for a directional sign

Lemma 11.19 (`st:cz-a:interpolation`). The products are equal
almost everywhere for the chosen L² representatives. The translated
input to the sign operator is itself an L² class.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal Topology SchwartzMap Real RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.CZ
namespace Interpolation

theorem square_identity (v : X) (φ : 𝓢(X,ℂ)) :
    let T := (signSymbol v).op
    let f : L2 := φ.toLp 2
    MemLp (T f) ⊤ volume ∧ ∃ g : L2,
      (∀ᵐ x ∂volume, g x = f x * T f x) ∧
      (∀ᵐ x ∂volume, T f x ^ 2 = 2 * T g x - f x ^ 2) := by
  let T := (signSymbol v).op
  let f : L2 := φ.toLp 2
  let A := {ξ | ⟪v,ξ⟫ < 0}
  have hm : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have h₁ : ∀ ξ ∈ Aᶜ, ∀ η ∈ Aᶜ, ξ + η ∈ Aᶜ := by
    simp only [A,mem_compl_iff,mem_setOf,not_lt,inner_add_right]
    exact fun _ hx _ hy => add_nonneg hx hy
  have h₂ : ∀ ξ ∈ A, ∀ η ∈ A, ξ + η ∈ A := by
    simp only [A,mem_setOf,inner_add_right]
    exact fun _ hx _ hy => add_neg hx hy
  obtain ⟨a,b,ha,hA,hta,htb,hb⟩ := half_piece (v := v) (c := 1) hm.compl h₁
    (fun _ hx => if_neg hx) (𝓕 φ)
  obtain ⟨u,w,hu,hU,htu,htw,hw⟩ := half_piece (v := v) (c := -1) hm h₂
    (fun _ hx => if_pos hx) (𝓕 φ)
  have he : f = a + u := by
    apply (Lp.fourierTransformₗᵢ X ℂ).injective
    change 𝓕 (φ.toLp 2) = 𝓕 (a + u)
    rw [SchwartzMap.toLp_fourier_eq,FourierTransform.fourier_add]
    apply Lp.ext
    filter_upwards [ha,hu,Lp.coeFn_add (𝓕 a : L2) (𝓕 u : L2),
      (𝓕 φ).coeFn_toLp 2 volume] with ξ h ha' he' hf
    rw [hf,he',Pi.add_apply,h,ha']
    by_cases h : ξ ∈ A <;> simp [h]
  have hs : T f = a - u := by
    rw [he,map_add,hta,htu,one_smul,neg_one_smul,sub_eq_add_neg]
  have ht : T (b-w) = b + w := by
    rw [map_sub,htb,htw,one_smul,neg_one_smul,sub_neg_eq_add]
  refine ⟨?_,b-w,?_,?_⟩
  · change MemLp (T f) ⊤ volume
    rw [hs]
    exact (hA.sub hU).ae_eq (Lp.coeFn_sub a u).symm
  · change ∀ᵐ x ∂volume, (b-w) x = f x * T f x
    rw [hs,he]
    filter_upwards [hb,hw,Lp.coeFn_sub b w,Lp.coeFn_add a u,Lp.coeFn_sub a u] with x h h' hg hf hs
    rw [hf,hg,hs,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,h,h']
    ring
  · change ∀ᵐ x ∂volume, T f x ^ 2 = 2 * T (b-w) x - f x ^ 2
    rw [hs,he,ht]
    filter_upwards [hb,hw,Lp.coeFn_add b w,Lp.coeFn_add a u,Lp.coeFn_sub a u] with x h h' hg hf hs
    rw [hf,hg,hs,Pi.add_apply,Pi.add_apply,Pi.sub_apply,h,h']
    ring

end Interpolation
end Curvature.Elliptic.CZ
