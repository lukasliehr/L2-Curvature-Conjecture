import Curvature.Initial.ForcedStrip.VectorTrace.Regular
import Curvature.Initial.ForcedStrip.VectorTrace.Path
import Curvature.Initial.ForcedStrip.LapseMultipliers

/-!
# Scalar bounds for the coordinates on a graph slice

Proposition 49.20 (`st:initial-angular:vector-trace-prop`).
Apply the embedding at order five quarters to the actual continuous
representative, on every slice. Removing the constant vector from a
coordinate does not affect its scalar tangential derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (leafH leafLp componentsH components timeSup)
open LapseMultipliers (vector vectorIndex vector_length vector_cost)
open Sobolev (Hs embeddingConstant)
open Phase (coordinate)

variable {τ : Types} {CL ε s : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {φ : Ambient → ℝ} {x : Ambient}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem cost_bounds (hc : 1 ≤ CL) :
    1 ≤ ENNReal.ofReal (cost CL) ∧
    ENNReal.ofReal (embeddingConstant 2 (5/4)).toReal ≤ ENNReal.ofReal (cost CL) ∧
    12 * ENNReal.ofReal CL ≤ ENNReal.ofReal (cost CL) := by
  have he := @ENNReal.toReal_nonneg (embeddingConstant 2 (5/4))
  unfold cost
  refine ⟨ENNReal.one_le_ofReal.mpr (by linarith),ENNReal.ofReal_le_ofReal (by linarith),?_⟩
  rw [show (12:ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem slice_le (F : Phase) (w : Sphere) (V : Ambient → Ambient) (c : Ambient)
    (i : Fin 3) (hs : s ∈ times 2) :
    leafH F w s (5/4) (coordinate (V - fun _ => c) i) ≤ M F w V c := by
  refine le_trans ?_ le_add_self
  exact (le_iSup₂_of_le s hs le_rfl).trans (Finset.single_le_sum
    (f := fun j => timeSup (fun t => leafH F w t (5/4) (coordinate (V - fun _ => c) j)))
    (fun _ _ => zero_le) (Finset.mem_univ i))

theorem pointwise (hφ : Regular (F.S w) φ) (hs : s ∈ times 2)
    (hf : leafH F w s (5/4) φ < ⊤) (y : Plane) :
    ‖φ (F.X w (s,y))‖ₑ ≤ ENNReal.ofReal (embeddingConstant 2 (5/4)).toReal *
      leafH F w s (5/4) φ := by
  obtain ⟨p,hp⟩ := Norms.finite_iff.mp hf.ne
  have hc : Continuous (fun z => (F.pullScalar w φ s z : ℂ)) :=
    Complex.continuous_ofReal.comp ((Leaf.smooth_of_regular hφ s).pull_continuous hs)
  have he := Hs.representative_unique (by norm_num : ((2:ℕ):ℝ)/2 < 5/4) p
    (hs₀ := by norm_num) hc (Norms.physical (hp.lower (by norm_num : (0:ℝ) ≤ 5/4))).symm
  have hb := Hs.representative_bound (by norm_num : ((2:ℕ):ℝ)/2 < 5/4) p y
  rw [← he,Complex.norm_real] at hb
  rw [leafH,hp.size_eq,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hb

theorem remainder_bound (H : Datum τ CL ε g k F) (hV : Regular (F.S w) V)
    (c : Ambient) (i : Fin 3) (hx : x ∈ F.S w) :
    ‖V x i - c i‖ₑ ≤ ENNReal.ofReal (cost CL) * M F w V c := by
  obtain ⟨h₁,h₂,_⟩ := cost_bounds H.ambient.constant
  by_cases hm : M F w V c = ⊤
  · rw [hm,ENNReal.mul_top (zero_lt_one.trans_le h₁).ne']
    exact le_top
  obtain ⟨⟨s,y⟩,hz,rfl⟩ := hx
  have hv := slice_le F w V c i hz.1
  exact (pointwise (regular_component (regular_remainder hV c) i) hz.1
    (hv.trans_lt (lt_top_iff_ne_top.mpr hm)) y).trans (mul_le_mul' h₂ hv)

theorem value_bound (H : Datum τ CL ε g k F) (hV : Regular (F.S w) V)
    (c : Ambient) (i : Fin 3) (hx : x ∈ F.S w) :
    ‖V x i‖ₑ ≤ ENNReal.ofReal (cost CL) * (‖c‖ₑ + M F w V c) := by
  have hc : ‖c i‖ₑ ≤ ‖c‖ₑ := enorm_le_iff_norm_le.mpr (PiLp.norm_apply_le c i)
  rw [mul_add]
  have hv := remainder_bound H hV c i hx
  conv_lhs => rw [← add_sub_cancel (c i) (V x i)]
  exact (enorm_add_le ..).trans (add_le_add
    (hc.trans ((one_mul _).symm.le.trans (mul_le_mul_left (cost_bounds H.ambient.constant).1 _))) hv)

theorem gradient_row (H : Datum τ CL ε g k F) (hφ : Regular (F.S w) φ)
    (hs : s ∈ times 2) {ρ : ℝ} (hρ : ρ ∈ Icc (-1/2:ℝ) 2)
    (hf : leafH F w s ρ φ < ⊤) :
    componentsH F w s (ρ-1) (components (vector ∘ F.dP g w φ)) ≤
      ENNReal.ofReal CL * leafH F w s ρ φ := by
  let ψ := fun x => (φ x : ℂ)
  have hψ : Leaf.Smooth F w s ψ := Leaf.smooth_of_regular (hφ.post Complex.ofRealCLM.contDiff) s
  have hz : F.dP g w (Complex.im ∘ ψ) = 0 := by
    funext x
    change F.dP g w (fun _ => 0) x = 0
    simp [Phase.dP,Phase.projection,Phase.gradScalar]
  have he : Leaf.gradient F g w ψ = Leaf.ofReal (coordinate (F.dP g w φ)) := by
    funext i x
    simp only [Leaf.gradient,hz,Pi.zero_apply,PiLp.zero_apply,Complex.ofReal_zero,
      mul_zero,add_zero]
    rfl
  have hh := H.calculus.leaf.derivative.gradient_classical F g w s hs hρ hψ hf
  rw [he,Leaf.hRow_ofReal] at hh
  refine le_trans (le_of_eq ?_) hh
  exact vectorIndex.sum_comp (fun j => leafH F w s (ρ-1) (coordinate (F.dP g w φ) j))

theorem gradient_two (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (hφ : Regular (F.S w) φ) (hs : s ∈ times 2) (hf : leafH F w s 1 φ < ⊤) :
    leafLp F g w s 2 (Low.vectorSize g (F.dP g w φ)) ≤
      12 * (ENNReal.ofReal CL * leafH F w s 1 φ) := by
  let A := vector ∘ F.dP g w φ
  have ha : Regular (F.S w) A := (regular_dP H hφ).post vector.contDiff
  have hc (i : Slot 1 0) : Continuous (F.pullScalar w (components A i) s) :=
    (Leaf.smooth_of_regular (ha.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff) s).pull_continuous hs
  have h := gradient_row H hφ hs (by norm_num : (1:ℝ) ∈ Icc (-1/2:ℝ) 2) hf
  rw [sub_self] at h
  rw [show Low.vectorSize g (F.dP g w φ) = Norms.magnitude g A from
    funext fun x => (vector_length (H.ambient.data.positive x) _).symm]
  exact (Norms.tensor_comparison H.ambient hs (H.low.slope_bound w s hs) hc).1.trans
    (mul_le_mul' (vector_cost H hsmall) h)

theorem dP_sub_const (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)
    (c : Ambient) (i : Fin 3) :
    F.dP g w (coordinate (V - fun _ => c) i) = F.dP g w (coordinate V i) := by
  funext x
  change F.dP g w (fun y => coordinate V i y - c i) x = _
  rw [Phase.dP,Phase.gradScalar,fderivWithin_sub_const]
  rfl

theorem gradient_bound (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (hV : Regular (F.S w) V) (c : Ambient) (i : Fin 3) (hs : s ∈ times 2) :
    leafLp F g w s 2 (Low.vectorSize g (F.dP g w (coordinate V i))) ≤
      ENNReal.ofReal (cost CL) * (‖c‖ₑ + M F w V c) := by
  obtain ⟨h₁,_,h₃⟩ := cost_bounds H.ambient.constant
  by_cases hm : M F w V c = ⊤
  · rw [hm,add_top,ENNReal.mul_top (zero_lt_one.trans_le h₁).ne']
    exact le_top
  have hv := (Norms.lower_le (by norm_num : (1:ℝ) ≤ 5/4) _).trans (slice_le F w V c i hs)
  rw [← dP_sub_const F g w V c i]
  refine (gradient_two H hsmall (regular_component (regular_remainder hV c) i) hs
    (hv.trans_lt (lt_top_iff_ne_top.mpr hm))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul' h₃ (hv.trans le_add_self)

end Curvature.Initial.ForcedStrip.VectorTrace
