import Curvature.Initial.Strip.Directional
import Curvature.Initial.Continuity.Flat
import Curvature.Initial.Strip.Data
import Curvature.Initial.Strip.FlatBounds

/-!
# The threshold and the two size cases

The constants are chosen in the order of Theorem 53.32. The
positive-size argument invokes the improvement witness only for
the original cutoff input. At size zero all prefixes come from
one affine solution on the whole half-line.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.Strip
open Parabolic.Graph (Field Plane Ambient Label Φ slope)
open Parabolic.Continuation (domain ε₀)
open Extension.Classical (Choices Setup Matrix3)
open Continuity (Incoming times box incoming_prefix)
open Annulus (Parameters CutoffInput)
open Local (rotate)
open Sobolev (axis)
local notation "εs" => Parabolic.Continuation.Threshold.ε

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

structure Uniform (e D CL CG : ℝ) (g k : Field) where
  local_data : Local.Prepared 1 g k
  data : Parabolic.Continuation.Data 1 (1/2) 2 g k
  small : Parabolic.Graph.deviation g ≤ εs
  zero : e = 0 → g = Flat.I ∧ k = Flat.O
  slope : CG*e ≤ εs/2
  height : CG*e ≤ 1/4
  lapse : CL*e ≤ 1/8
  S : Matrix3 → WithTop ℝ
  member : ∀ Q : Matrix3, Qᵀ*Q = 1 → Directional e D CL CG g k Q (S Q)

variable {c : Choices} {A : Setup c} {p : Parameters A} {C D CL CG εL e : ℝ}

theorem flat_direction (hD : 0 < D) (hL : 0 < CL) (hG : 0 < CG) {Q : Matrix3}
    (hQ : Qᵀ*Q = 1) : Nonempty (Directional 0 D CL CG Flat.I Flat.O Q ⊤) := by
  refine ⟨⟨Flat.incoming hQ,WithTop.coe_lt_top _,Flat.collar hQ,
    fun _ => ⟨rfl,fun _ _ y => Flat.height_at hQ _ y⟩,
    fun h => False.elim (lt_irrefl _ h),fun _ hb => Flat.bounds hQ hb hD hL hG⟩⟩

theorem flat_uniform (hD : 0 < D) (hL : 0 < CL) (hG : 0 < CG) :
    Nonempty (Uniform 0 D CL CG Flat.I Flat.O) := by
  have he : Parabolic.Graph.deviation Flat.I ≤ εs := ciSup_le fun x => by
    change ‖euclideanOperator (Flat.I x - 1)‖ ≤ _
    exact (opNorm_le_frobenius _).trans (by
      rw [Flat.I,sub_self,norm_zero]
      exact Parabolic.Continuation.Threshold.positive.le)
  have hc : Parabolic.Continuation.Data 1 (1/2) 2 Flat.I Flat.O := by
    refine ⟨Flat.prepared.toData,by norm_num,by norm_num,fun x v => ?_⟩
    rw [Flat.I,Parabolic.Graph.form_one,real_inner_self_eq_norm_sq]
    constructor <;> nlinarith [sq_nonneg ‖v‖]
  refine ⟨⟨Flat.prepared,hc,he,fun _ => ⟨rfl,rfl⟩,?_,?_,?_,fun _ => ⊤,
    fun _ hQ => (flat_direction hD hL hG hQ).some⟩⟩
  · rw [mul_zero]
    exact half_pos Parabolic.Continuation.Threshold.positive |>.le
  · norm_num
  · norm_num

variable (h : Improvement.Witness p C D CL CG εL) (d : CutoffInput p)
    (hl : d.d.η.toReal ≤ threshold C εL)

include h hl in
theorem positive_direction (hp : Continuity.Prepared C d.d.η.toReal d.g d.k)
    {Q : Matrix3} (hQ : Qᵀ*Q = 1) :
    ∃ S, Nonempty (Directional d.d.η.toReal D CL CG d.g d.k Q S) := by
  obtain ⟨S,u,hs,_,hc,_⟩ := Continuity.flat_start hp hQ rfl
  obtain ⟨ht,hb⟩ := Propagation.bootstrap h d (threshold_bounds h hl).1 hp
    (Charts.axes hQ) u hc.height hs
  exact ⟨S,⟨⟨u,ht,hc.height,fun hz => False.elim (hp.positive_size.ne' hz),
    fun _ b ht => (hb b ht).bootstrap,fun b ht => (hb b ht).bounds⟩⟩⟩

include h hl in
theorem positive_uniform (hp : Continuity.Prepared C d.d.η.toReal d.g d.k) :
    Nonempty (Uniform d.d.η.toReal D CL CG d.g d.k) := by
  classical
  have hx (Q : Matrix3) : ∃ S, ∀ _ : Qᵀ*Q = 1,
      Nonempty (Directional d.d.η.toReal D CL CG d.g d.k Q S) := by
    by_cases hQ : Qᵀ*Q = 1
    · obtain ⟨S,hS⟩ := positive_direction h d hl hp hQ
      exact ⟨S,fun _ => hS⟩
    exact ⟨⊤,fun hh => False.elim (hQ hh)⟩
  choose S hs using hx
  obtain ⟨_,_,ht,h₁,h₂,h₃⟩ := threshold_bounds h hl
  exact ⟨⟨hp.local_data,hp.continuation,hp.deviation.trans ht,
    fun hz => False.elim (hp.positive_size.ne' hz),h₁,h₂,h₃,S,fun Q hQ => (hs Q hQ).some⟩⟩

include h hl in
theorem uniform {CD : ℝ} {T : ℕ → ℝ} (hd : Annulus.Defects.Conclusion d CD T)
    (hc : 1 ≤ CD) (hc₀ : √2 * CD ≤ C) :
    Nonempty (Uniform d.d.η.toReal D CL CG d.g d.k) := by
  rcases (show 0 ≤ d.d.η.toReal from ENNReal.toReal_nonneg).eq_or_lt with hz|hz
  · obtain ⟨hg,hk⟩ := zero hd hz.symm
    rw [← hz,hg,hk]
    exact flat_uniform (zero_lt_one.trans_le h.D_one) (zero_lt_one.trans_le h.CL_one)
      (zero_lt_one.trans_le h.geometric)
  obtain ⟨_,hu,ht,_⟩ := threshold_bounds h hl
  exact positive_uniform h d hl (prepared hd hc hc₀ hz hu ht)

end Curvature.Initial.Strip
