import Curvature.Initial.IncomingMultipliers.Chain

/-!
# The full horizontal multiplier range

Lemma 53.22 (`st:fd067-2:incoming`). The small parameter t
bounds all first derivatives. The zeroth order weight w is
one for the ordinary coefficients and t for the small ones.
Both endpoint orders use the same second planar multiplier test.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingMultipliers
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times)
open RicciCoordinates (Mat grad form)
open Sobolev (axis classicalGradient)
open ForcedStrip.Norms (Horizontal Represents size)
open Horizontal.FourierDerivative (part)
open PlanarMultipliers (Action)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


theorem bound_of_parts {m : Scalar} {K L : ℝ} (hm : ContDiff ℝ ∞ m)
    (hk : 0 ≤ K) (hl : 0 ≤ L) (hs : ∀ y, |m y| ≤ K)
    (hp : ∑ i, size (1/2) (part i (embed m)) ≤ ENNReal.ofReal L) :
    Bound m (PlanarMultipliers.constant * (K + L)) L := by
  obtain ⟨hb,hk'⟩ := scale_bound hm hk hs
  have hc := PlanarMultipliers.constant_one
  have hi (i) : size (1/2) (part i (embed m)) ≠ ⊤ :=
    (((Finset.single_le_sum (f := fun j => size (1/2) (part j (embed m)))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans hp).trans_lt ENNReal.ofReal_lt_top).ne
  have h₂ : PlanarMultipliers.Second (embed m) :=
    ⟨Complex.ofRealCLM.contDiff.comp hm,hb,hi⟩
  refine ⟨hm,fun y => (hs y).trans ((le_add_of_nonneg_right hl).trans
    (le_mul_of_one_le_left (add_nonneg hk hl) hc)),hp,fun r hr => ?_⟩
  obtain ⟨A⟩ := PlanarMultipliers.second h₂ hr
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_sum (fun i _ => hi i),ENNReal.toReal_ofReal hl] at hu
  exact A.enlarge (mul_le_mul_of_nonneg_left (add_le_add hk' hu) (zero_le_one.trans hc))

variable {ι : Type} {P : Samples ι} {F : State → ℝ} {w : ι → ℝ}

namespace Generated
variable (h : Generated P) (hF : Smooth P F)
include h hF

theorem parts :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s,
      ∑ i, size (1/2) (part i (embed (fun y => F (P.z s y)))) ≤ ENNReal.ofReal (B * P.t s) := by
  choose K hK hb using fun i => h.half (h.chain hF i)
  refine ⟨∑ i, K i,Finset.sum_nonneg fun i _ => hK i,fun s => ?_⟩
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hK i) (P.pos s))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [part_embed (hF.comp s)]
  exact hb i s

theorem result (hw : ∀ i, P.t i ≤ w i)
    (hs : ∃ K : ℝ, 0 ≤ K ∧ ∀ i y, |F (P.z i y)| ≤ K * w i) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ i, Bound (fun y => F (P.z i y)) (L * w i) (L * P.t i) := by
  obtain ⟨K,hK,hs⟩ := hs
  obtain ⟨B,hB,hb⟩ := h.parts hF
  let L := max 1 (max B (PlanarMultipliers.constant * (K + B)))
  have ht : B ≤ L := (le_max_left ..).trans (le_max_right ..)
  have hc : PlanarMultipliers.constant * (K+B) ≤ L := (le_max_right ..).trans (le_max_right ..)
  refine ⟨L,le_max_left ..,fun i => ?_⟩
  have hn := P.pos i
  have hw' := hn.trans (hw i)
  refine (bound_of_parts (hF.comp i) (mul_nonneg hK hw') (mul_nonneg hB hn) (hs i) (hb i)).enlarge
    ?_ (mul_le_mul_of_nonneg_right ht hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hw')
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw i) hB))
    (zero_le_one.trans PlanarMultipliers.constant_one)

theorem ordinary :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ i, Bound (fun y => F (P.z i y)) L (L * P.t i) := by
  obtain ⟨K,hK,hb⟩ := hF.sup
  simpa only [mul_one] using h.result hF (w := fun _ => 1) P.small
    ⟨K,hK,fun i y => (hb i y).trans_eq (mul_one _).symm⟩

end Generated
end Curvature.Initial.IncomingMultipliers
