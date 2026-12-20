import Curvature.Extension.Classical.Products
import Curvature.Sobolev.ComplexTests

/-!
# Weak Leibniz rule on the coupled spaces

The derivative terms of Lemma 42.5, `st:classical-extension:map`.
The identities hold in the Hilbert spaces themselves. Finite expansion
is used only to reduce the weak product rule to real scalar entries.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal

namespace Curvature.Extension.Classical

open Weighted Mixed

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

section Linear

variable [CompleteSpace E] [CompleteSpace F]

theorem dA_weak (i : Spatial) (u : A E) :
    Sobolev.HasWeakDeriv volume ⊤ [Sobolev.axis i] u.repr (dA E i u).repr :=
  (u.mem.1.first_weak i).congr EventuallyEq.rfl (dA_repr i u).symm

theorem dT_weak (i : Spatial) (u : T E) :
    Sobolev.HasWeakDeriv volume ⊤ [Sobolev.axis i] u.repr (dT E i u).repr :=
  (u.mem.1.first_weak i).congr EventuallyEq.rfl (dT_repr i u).symm

theorem dA_mapField (φ : E →L[ℝ] F) (i : Spatial) (u : A E) :
    dA F i (mapField (orderedLayout 2) (-1/2) φ u) =
      mapField (orderedLayout 1) (-3/2) φ (dA E i u) := by
  apply Space.ext
  exact ((dA_weak i _).eq_of_source ((dA_weak i u).postcomp φ)
    (mapField_repr φ u)).trans (mapField_repr φ (dA E i u)).symm

theorem dT_mapField (φ : E →L[ℝ] F) (i : Spatial) (u : T E) :
    dT F i (mapField (orderedLayout 1) (-3/2) φ u) =
      mapField (orderedLayout 0) (-5/2) φ (dT E i u) := by
  apply Space.ext
  exact ((dT_weak i _).eq_of_source ((dT_weak i u).postcomp φ)
    (mapField_repr φ u)).trans (mapField_repr φ (dT E i u)).symm

end Linear

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace G]

private theorem projected_local {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
      {w : X → D} (h : LocalSobolev ⊤ 1 w) (L : D →L[ℝ] ℝ) :
      LocalSobolev ⊤ 1 (L ∘ w) :=
    ⟨map_local L h.localL2, fun α => ⟨_, map_local L (h.derivative_local α), map_weak L h α⟩⟩

private theorem coord_product {i : Spatial} (φ : E →L[ℝ] ℝ) (ψ : F →L[ℝ] ℝ)
    {u du : X → E} {v dv : X → F}
    (hu : LocalSobolev ⊤ 1 u) (hv : LocalSobolev ⊤ 1 v)
    (du' : Sobolev.HasWeakDeriv volume ⊤ [Sobolev.axis i] u du)
    (dv' : Sobolev.HasWeakDeriv volume ⊤ [Sobolev.axis i] v dv) :
    Sobolev.HasWeakDeriv volume ⊤ [Sobolev.axis i]
      (fun x => φ (u x) * ψ (v x))
      (fun x => φ (du x) * ψ (v x) + φ (u x) * ψ (dv x)) := by
  have h₁ := projected_local hu φ
  have h₂ := projected_local hv ψ
  refine (h₁.weak_mul h₂ i).congr EventuallyEq.rfl ?_
  filter_upwards [(h₁.first_weak i).unique (du'.postcomp φ),
    (h₂.first_weak i).unique (dv'.postcomp ψ)] with x he hf
  rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, he, hf]
  rfl

theorem weak_bilinear {i : Spatial} (B : E →L[ℝ] F →L[ℝ] G)
    {u du : X → E} {v dv : X → F}
    (hu : LocalSobolev ⊤ 1 u) (hv : LocalSobolev ⊤ 1 v)
    (du' : Sobolev.HasWeakDeriv volume ⊤ [Sobolev.axis i] u du)
    (dv' : Sobolev.HasWeakDeriv volume ⊤ [Sobolev.axis i] v dv) :
    Sobolev.HasWeakDeriv volume ⊤ [Sobolev.axis i]
      (fun x => B (u x) (v x))
      (fun x => B (du x) (v x) + B (u x) (dv x)) := by
  let b := stdOrthonormalBasis ℝ E
  let c := stdOrthonormalBasis ℝ F
  let H := fun j k => (ContinuousLinearMap.id ℝ ℝ).smulRight (B (b j) (c k))
  have hd := Sobolev.HasWeakDeriv.finset_sum Finset.univ fun j _ =>
    Sobolev.HasWeakDeriv.finset_sum Finset.univ fun k _ =>
      (coord_product (coordinate b j) (coordinate c k) hu hv du' dv').postcomp (H j k)
  have he (x : E) (y : F) :
      ∑ j, ∑ k, H j k (coordinate b j x * coordinate c k y) = B x y := by
    conv_rhs => rw [← b.sum_repr x, ← c.sum_repr y]
    simp only [H, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      coordinate_apply, mul_smul, map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  simpa only [Function.comp_apply, map_add, Finset.sum_add_distrib, he] using hd

theorem dT_mulAT (B : E →L[ℝ] F →L[ℝ] G) (i : Spatial) (u : A E) (v : T F) :
    dT G i (mulAT B u v) = mulTT B (dA E i u) v + mulAZ B u (dT F i v) := by
  apply Space.ext
  have hd := weak_bilinear B (u.mem.1.of_le (by decide : 1 ≤ 2)) v.mem.1
    (dA_weak i u) (dT_weak i v)
  have hs : (mulAT B u v).repr =ᵐ[vol ⊤] fun x => B (u.repr x) (v.repr x) :=
    ae_restrict_of_ae (mulAT_repr B u v)
  refine ((dT_weak i _).eq_of_source hd hs).trans ?_
  refine EventuallyEq.trans ?_ (Space.repr_add _ _).symm
  exact ae_restrict_of_ae ((mulTT_repr B (dA E i u) v).add (mulAZ_repr B u (dT F i v))).symm

end Curvature.Extension.Classical
