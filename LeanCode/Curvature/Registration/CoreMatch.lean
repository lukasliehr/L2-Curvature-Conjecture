import Curvature.Registration.CoreMatch.Face
import Curvature.Registration.CoreMatch.Inverse
import Curvature.Registration.WaveHit.Basic

/-!
# Initial isometry around a compact set of labels

Step 2 of `st:fd217-1:registration`. Apply same-side matching on the
given common label space, then keep the open part of the graph on
which both clock values are below the prescribed threshold. The two
cap identities in each direction hold at every initial point of the
remaining domain, beyond the original compact set as well.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf ambient)
open Einstein.Cap (Half Compatible)
open CoreMatch (face face_metric face_second inverse_face open_match)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace Half M] [ChartedSpace Half M']
    [IsManifold I ∞ M] [IsManifold I ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField I M} {g' : BilinearField I M'}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I J' g' t' ι' F')

theorem core_match (hd : d.Smooth) (hd' : d'.Smooth) {a : ℝ} (ha : 0 < a)
    {K : Set D.M} (hc : IsCompact K) :
    ∃ e : OpenPartialHomeomorph M M', WaveHit.Match I I g g' t t' ι ι' a e ∧
      ∀ x ∈ K, ι x ∈ e.source := by
  have H : Compatible (face d hd) (face d' hd') :=
    ⟨(face_metric d hd).trans (face_metric d' hd').symm,
      (face_second d hd).trans (face_second d' hd').symm⟩
  obtain ⟨e,he,hK⟩ := open_match H hc
  let U := (e.source ∩ e ⁻¹' (t' ⁻¹' Iio a)) ∩ t ⁻¹' Iio a
  have hU : IsOpen U := (e.continuousOn.isOpen_inter_preimage e.open_source
    (isOpen_Iio.preimage d'.space.slab.clock.continuous)).inter
      (isOpen_Iio.preimage d.space.slab.clock.continuous)
  let W := e.restrOpen U hU
  have hs : W.source ⊆ e.source := fun _ h => h.1
  have ht : W.target ⊆ e.target := fun _ h => h.1
  have hleft (p) (hp : p ∈ W.source) : t p < a := hp.2.2
  have hright (q) (hq : q ∈ W.target) : t' q < a := by
    have hh : t' (e (e.symm q)) < a := hq.2.1.2
    rwa [e.right_inv (ht hq)] at hh
  have hι : ambient F 0 = ι := funext d.initial
  have hι' : ambient F' 0 = ι' := funext d'.initial
  rw [← hι,← hι']
  refine ⟨W,⟨hleft,hright,he.isometry.restrict W.open_source hs,
    he.inverse.restrict W.open_target ht,?_,fun x hx => he.labels x (hs hx),
    fun x hx => he.normal x (hs hx),fun x hx => (inverse_face he x (ht hx)).1,
    fun x hx => (inverse_face he x (ht hx)).2⟩,?_⟩
  · intro p hp v
    exact (d.space.slab.future_iff_dt_pos p v).symm.trans
      ((he.future p (hs hp) v).trans (d'.space.slab.future_iff_dt_pos _ _))
  · intro x hx
    have hp := hK x hx
    have h₁ : t (ambient F 0 x) < a := (d.product.level 0 J.zero x).trans_lt ha
    have h₂ : t' (e ((face d hd).j x)) < a := by
      rw [he.labels x hp]
      exact (d'.product.level 0 J'.zero x).trans_lt ha
    exact ⟨hp,⟨hp,h₂⟩,h₁⟩

end Curvature.Registration
