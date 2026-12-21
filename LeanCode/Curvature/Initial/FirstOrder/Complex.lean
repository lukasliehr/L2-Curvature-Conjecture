import Curvature.Initial.FirstOrder.Result

/-!
# Recombining the two real components of a complexified tensor

For `st:fd067-1:graph-first-order`, the trace with values in the
complexified scalar space has the prescribed complex representative.
Its sum of half-order norms does not exceed the sum of the real
and imaginary trace norms already estimated on the whole interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Field Ambient Label Φ)
open Continuity (times)
open Sobolev (Hs Complexified)
open Sobolev.Complexified (ofPair)

variable {ι : Type*} [Fintype ι] {b D ε : ℝ} {g : Field} {f : Label → ℝ}
    {T : Fin 2 × ι → Ambient → ℝ} {u v : Ambient → ℝ}

abbrev ComplexTrace (b : ℝ) := C(times b,Hs (1/2) 2 (Complexified ℝ))

def combine (z w : Trace b) : ComplexTrace b :=
  ⟨fun t => (z t).val + Complex.I • (w t).val,
    (continuous_subtype_val.comp z.continuous).add
      ((continuous_const (y := Complex.I)).smul (continuous_subtype_val.comp w.continuous))⟩

theorem combine_bound (z w : Trace b) (t : times b) :
    ‖combine z w t‖ₑ ≤ ‖z t‖ₑ + ‖w t‖ₑ := by
  refine (enorm_add_le (z t).val (Complex.I • (w t).val)).trans_eq ?_
  rw [← ofReal_norm (Complex.I • (w t).val),norm_smul,Complex.norm_I,one_mul,ofReal_norm]
  rfl

theorem combine_size (z : Fin 2 × ι → Trace b) :
    (⨆ t : times b, ∑ i, ‖combine (z (0,i)) (z (1,i)) t‖ₑ) ≤ traceSize z := by
  refine iSup_le fun t => le_iSup_of_le t ?_
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => combine_bound _ _ _

omit [Fintype ι] in
theorem combine_value {z : Fin 2 × ι → Trace b} (hz : Represents b f T z)
    (i : ι) (t : times b) :
    ⇑(Hs.physical (by norm_num) (combine (z (0,i)) (z (1,i)) t)) =ᵐ[volume]
      fun y => ofPair (T (0,i) (Φ f (t,y))) (T (1,i) (Φ f (t,y))) := by
  let R := z (0,i) t
  let I := z (1,i) t
  let P := Hs.physical (d := 2) (E := Complexified ℝ) (by norm_num : (0:ℝ) ≤ 1/2)
  change ⇑(P (R.val + Complex.I • I.val)) =ᵐ[volume] _
  rw [map_add,map_smul]
  filter_upwards [Lp.coeFn_add (P R.val) (Complex.I • P I.val),Lp.coeFn_smul Complex.I (P I.val),
    Hs.realPhysical_embed (by norm_num) R,Hs.realPhysical_embed (by norm_num) I,
    hz (0,i) t,hz (1,i) t] with y ha hs hR hI he hi
  change _ = P R.val y at hR
  change _ = P I.val y at hI
  rw [ha,Pi.add_apply,hs,Pi.smul_apply,← hR,← hI]
  unfold R I
  rw [he,hi]
  rfl

theorem Result.complex_trace (h : Result b g f T u v ε D) (he : energy b g f u v < ⊤) :
    ∃ z : ι → ComplexTrace b,
      (∀ i, ∀ t : times b, ⇑(Hs.physical (by norm_num) (z i t)) =ᵐ[volume]
        fun y => ofPair (T (0,i) (Φ f (t,y))) (T (1,i) (Φ f (t,y)))) ∧
      Bx b f T + eLpNorm u 6 (stripVolume b g f) + supLeaf b g f u 2 + supLeaf b g f u 4 +
        (⨆ t : times b, ∑ i, ‖z i t‖ₑ) ≤ ENNReal.ofReal D * energy b g f u v := by
  obtain ⟨z,hz,hb⟩ := h.bound he
  exact ⟨fun i => combine (z (0,i)) (z (1,i)),combine_value hz,
    (add_le_add le_rfl (combine_size z)).trans hb⟩

theorem Result.complex_vanishing (h : Result b g f T u v ε D)
    (hz : ∀ i y, T i (Φ f (-2,y)) = 0)
    (hd : eLpNorm v 2 (stripVolume b g f) < ⊤) :
    ∃ z : ι → ComplexTrace b,
      (∀ i, ∀ t : times b, ⇑(Hs.physical (by norm_num) (z i t)) =ᵐ[volume]
        fun y => ofPair (T (0,i) (Φ f (t,y))) (T (1,i) (Φ f (t,y)))) ∧
      Bx b f T + eLpNorm u 6 (stripVolume b g f) + supLeaf b g f u 2 + supLeaf b g f u 4 +
        (⨆ t : times b, ∑ i, ‖z i t‖ₑ) + energy b g f u v ≤
          ENNReal.ofReal D * eLpNorm v 2 (stripVolume b g f) := by
  obtain ⟨z,hz',hb⟩ := h.vanishing hz hd
  exact ⟨fun i => combine (z (0,i)) (z (1,i)),combine_value hz',
    (add_le_add (add_le_add le_rfl (combine_size z)) le_rfl).trans hb⟩

end Curvature.Initial.FirstOrder
