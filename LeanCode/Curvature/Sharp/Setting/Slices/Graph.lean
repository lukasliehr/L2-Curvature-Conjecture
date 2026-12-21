import Curvature.Sharp.Setting.Slices.Value
import Curvature.Weighted.WeakCalculus.Partial

/-!
# Recovering an H¹ class from the graph of its gradient

Step 3 of Definition 23.1. On the subspace of value and gradient
pairs the inverse to the graph map is continuous. Its norm identity
uses the full Euclidean length of the two derivative entries.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)
open Fourier.ProductL2 (slice slice_mem coe_slice)
open Fourier.TimeSlices (window length WeakTime Represents)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace SlabGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Pair (E : Type*) [NormedAddCommGroup E] :=
  L2Class 2 E × L2Class 2 (Gradient 2 E)

theorem congr {f f' : X → E} {G G' : X → Gradient 2 E} (h : HasWeakGradient ⊤ f G)
    (hf : f =ᵐ[volume] f') (hG : G =ᵐ[volume] G') : HasWeakGradient ⊤ f' G' :=
  ⟨h.1.congr (ae_restrict_of_ae hf),fun i => (h.2 i).congr (ae_restrict_of_ae hf)
    (ae_restrict_of_ae (hG.mono fun _ he => congrArg (fun y : Gradient 2 E => y i) he))⟩

def graph (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Submodule ℝ (Pair E) where
  carrier := {z | HasWeakGradient ⊤ z.1 z.2}
  zero_mem' := by
    have hz : HasWeakGradient ⊤ (0 : X → E) (0 : X → Gradient 2 E) :=
      ⟨locallyIntegrableOn_zero,fun _ =>
        ⟨locallyIntegrableOn_zero,locallyIntegrableOn_zero,fun _ => by simp⟩⟩
    exact congr hz (Lp.coeFn_zero _ _ _).symm (Lp.coeFn_zero _ _ _).symm
  add_mem' {p q} hp hq := by
    have hh : HasWeakGradient ⊤ (⇑p.1 + ⇑q.1) (⇑p.2 + ⇑q.2) :=
      ⟨hp.1.add hq.1,fun i => (hp.2 i).add (hq.2 i)⟩
    exact congr hh (Lp.coeFn_add _ _).symm (Lp.coeFn_add _ _).symm
  smul_mem' c p hp := by
    have hh : HasWeakGradient ⊤ (c • ⇑p.1) (c • ⇑p.2) :=
      ⟨((Lp.memLp p.1).const_smul c).locallyIntegrable (by norm_num)
        |>.locallyIntegrableOn _,fun i => (hp.2 i).smul c⟩
    exact congr hh (Lp.coeFn_smul c _).symm (Lp.coeFn_smul c _).symm

variable [CompleteSpace E]

theorem member (z : graph E) :
    ∃ u : H 1 E, Hs.physical zero_le_one u = z.val.1 := by
  have hw : HasWeakGradient ⊤ z.val.1 z.val.2 := z.property
  obtain ⟨G,hG,_⟩ := Sobolev.weak_gradient_components hw
  have hh : Sobolev.HasL2Partials 1 z.val.1 := by
    intro α hα
    have hl : (Sobolev.coordinateDirections α).length ≤ 1 := by
      rw [Sobolev.coordinateDirections_length]; exact Sobolev.mem_indices.mp hα
    unfold Sobolev.HasWeakPartial
    cases he : Sobolev.coordinateDirections α with
    | nil => exact ⟨_,HasWeakDeriv.refl hw.1⟩
    | cons v l =>
      have hm : v ∈ Sobolev.coordinateDirections α := by rw [he]; simp
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hm
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hj
      rw [he,List.length_cons] at hl
      rw [List.length_eq_zero_iff.mp (by omega : l.length = 0)]
      exact ⟨_,hG j⟩
  have lift (s : ℝ) (hs : 0 ≤ s) (h₁ : s = (1:ℕ)) :
      ∃ u : H s E, Hs.physical hs u = z.val.1 := by
    subst s
    exact (Hs.mem_integer_iff 1 z.val.1).mpr hh
  exact lift 1 zero_le_one Nat.cast_one.symm

def inverseLinear : graph E →ₗ[ℝ] H 1 E where
  toFun z := (member z).choose
  map_add' x y := by
    apply Hs.physical_injective zero_le_one
    rw [map_add,(member _).choose_spec,(member _).choose_spec,(member _).choose_spec]
    rfl
  map_smul' c x := by
    apply Hs.physical_injective zero_le_one
    rw [RingHom.id_apply,← Complex.coe_smul,map_smul,Complex.coe_smul,(member _).choose_spec,(member _).choose_spec]
    rfl

theorem inverse_norm (z : graph E) :
    ‖inverseLinear z‖ ^ 2 = ‖z.val.1‖ ^ 2 + ‖z.val.2‖ ^ 2 := by
  have he : Hs.physical zero_le_one (inverseLinear z) = z.val.1 := (member z).choose_spec
  have h : HasWeakGradient ⊤ (Hs.physical zero_le_one (inverseLinear z)) z.val.2 := by
    rw [he]; exact z.property
  rw [Hs.norm_one_sq h,he]

def inverse : graph E →L[ℝ] H 1 E :=
  inverseLinear.mkContinuous 2 fun z => by
    apply le_of_sq_le_sq _ (by positivity)
    rw [inverse_norm]
    have ha : ‖z.val.1‖ ≤ ‖z‖ := norm_fst_le z.val
    have hb : ‖z.val.2‖ ≤ ‖z‖ := norm_snd_le z.val
    nlinarith [sq_nonneg ‖z‖,norm_nonneg z.val.1,norm_nonneg z.val.2]

theorem physical_inverse (z : graph E) : Hs.physical zero_le_one (inverse z) = z.val.1 :=
  (member z).choose_spec

end SlabGraph
end Curvature.Sharp
