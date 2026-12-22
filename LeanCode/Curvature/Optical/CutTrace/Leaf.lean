import Curvature.Optical.CutTrace.Gradient
import Curvature.Optical.CutTrace.Positive.Controlled

/-!
# Leaf bounds for the optical entries and their quadratic terms

Keep the incoming form in the same frame and use its signed identity.
All products estimated here are classical L² functions. This supplies
both their negative Sobolev bounds and the bulk bound needed in the
Gauss equation.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sharp.Frame (SlabField)
open Sharp.ProductEnvelope (cost cost_pos cost_one_le)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s K η t B D : ℝ} {H : Hodge.Setting s E M} {P : Planar.Geometry K s}

structure Two (f : X → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  continuous : Continuous f
  norm : eLpNorm f 2 volume ≤ ENNReal.ofReal B

variable {f g : X → ℝ}

theorem Two.weak (h : Two f B) : Weak (-(1/2)) f B :=
  Weak.of_L2 h.continuous h.nonneg h.norm

theorem Two.add (h : Two f B) (k : Two g D) :
    Two (fun x => f x + g x) (B+D) := by
  refine ⟨add_nonneg h.nonneg k.nonneg,h.continuous.add k.continuous,?_⟩
  rw [ENNReal.ofReal_add h.nonneg k.nonneg]
  exact (eLpNorm_add_le h.continuous.aestronglyMeasurable k.continuous.aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add h.norm k.norm)

theorem Two.sub (h : Two f B) (k : Two g D) :
    Two (fun x => f x - g x) (B+D) := by
  refine ⟨add_nonneg h.nonneg k.nonneg,h.continuous.sub k.continuous,?_⟩
  rw [ENNReal.ofReal_add h.nonneg k.nonneg]
  exact (eLpNorm_sub_le h.continuous.aestronglyMeasurable k.continuous.aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add h.norm k.norm)

theorem Two.sum₂ {F : Pair → X → ℝ} (h : ∀ i, Two (F i) B) :
    Two (fun x => ∑ i, F i x) (2 * B) := by
  simpa only [Fin.sum_univ_two,two_mul] using (h 0).add (h 1)

theorem Two.half (h : Two f B) : Two (fun x => f x / 2) (B/2) := by
  refine ⟨div_nonneg h.nonneg (by norm_num),h.continuous.div_const _,?_⟩
  have he : (fun x => f x / 2) = (2:ℝ)⁻¹ • f := by funext x; rw [Pi.smul_apply,smul_eq_mul]; ring
  rw [he,eLpNorm_const_smul,Real.enorm_of_nonneg (by positivity : 0 ≤ (2:ℝ)⁻¹)]
  refine (mul_le_mul_right h.norm _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),inv_mul_eq_div]

namespace LeafBound

theorem of_positive (hf : ContDiff ℝ ∞ f) (h : Positive (1/2) f B) :
    LeafBound f (cost*B) :=
  ⟨hf,(Weak.of_positive hf.continuous h).mono (le_mul_of_one_le_left h.nonneg cost_one_le),h.four⟩

theorem mono (h : LeafBound f B) (hle : B ≤ D) : LeafBound f D :=
  ⟨h.smooth,h.half.mono hle,h.four.trans (ENNReal.ofReal_le_ofReal hle)⟩

theorem add (h : LeafBound f B) (k : LeafBound g D) :
    LeafBound (fun x => f x + g x) (B+D) := by
  refine ⟨h.smooth.add k.smooth,h.half.add k.half,?_⟩
  rw [ENNReal.ofReal_add h.half.nonneg k.half.nonneg]
  exact (eLpNorm_add_le h.half.continuous.aestronglyMeasurable k.half.continuous.aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans (add_le_add h.four k.four)

theorem sum₂ {F : Pair → X → ℝ} (h : ∀ i, LeafBound (F i) B) :
    LeafBound (fun x => ∑ i, F i x) (2*B) := by
  simpa only [Fin.sum_univ_two,two_mul] using (h 0).add (h 1)

theorem scale (h : LeafBound f B) (c : ℝ) : LeafBound (fun x => c * f x) (|c| * B) := by
  refine ⟨contDiff_const.mul h.smooth,h.half.scale c,?_⟩
  change eLpNorm (c • f) 4 volume ≤ _
  rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right h.four _

theorem product (h : LeafBound f B) (k : LeafBound g D) : Two (fun x => f x * g x) (B*D) :=
  ⟨mul_nonneg h.half.nonneg k.half.nonneg,h.half.continuous.mul k.half.continuous,
    product_L2 h.half.continuous.aestronglyMeasurable k.half.continuous.aestronglyMeasurable
      h.half.nonneg h.four k.four⟩

end LeafBound

def leafCost (K : ℝ) := 3 * cost * positiveCost K

structure Leaf (H : Hodge.Setting s E M) (t B : ℝ) : Prop where
  out : ∀ i j, LeafBound (fun x => second H H.χ i j (t,x)) B
  incoming : ∀ i j, LeafBound (fun x => second H H.χBar i j (t,x)) B
  torsion : ∀ i, LeafBound (fun x => first H H.kappa i (t,x)) B

theorem Assumptions.leaf (h : Assumptions H P η) (r : Rows H) (ht : t ∈ Icc 0 s) :
    Leaf H t (leafCost K * η) := by
  have hc := h.controls
  have h₁ (i j) := LeafBound.of_positive
    (smooth_slice (h.second_smooth (chi_smooth H) i j) ht) ((hc.chi i j).half t ht)
  have h₂ (i j) := LeafBound.of_positive
    (smooth_slice (h.second_smooth (kP_smooth H) i j) ht) ((hc.kP i j).half t ht)
  have h₃ (i) := LeafBound.of_positive
    (smooth_slice (h.first_smooth (kappa_smooth H) i) ht) ((hc.kappa i).half t ht)
  have hb : cost * (positiveCost K * η) ≤ leafCost K * η := by
    unfold leafCost
    linarith only [(h₁ 0 0).half.nonneg]
  refine ⟨fun i j => (h₁ i j).mono hb,?_,fun i => (h₃ i).mono hb⟩
  intro i j
  have he : (fun x => second H H.χBar i j (t,x)) =
      fun x => (-1) * second H H.χ i j (t,x) + (-2) * second H H.kP i j (t,x) := by
    funext x
    rw [r.incoming t ht]
    ring
  rw [he]
  refine (((h₁ i j).scale (-1)).add ((h₂ i j).scale (-2))).mono ?_
  norm_num [leafCost]
  exact le_of_eq (by ring)

namespace Leaf

variable (h : Leaf H t B)
include h

theorem trace_out : LeafBound (fun x => trace H H.χ (t,x)) (2*B) :=
  LeafBound.sum₂ (fun i => h.out i i)

theorem trace_in : LeafBound (fun x => trace H H.χBar (t,x)) (2*B) :=
  LeafBound.sum₂ (fun i => h.incoming i i)

theorem quadratic_bound : Two (fun x => quadratic H (t,x)) (4*B^2) := by
  have h₁ := Two.sum₂ (fun i => Two.sum₂ (fun j => (h.out i j).product (h.incoming i j)))
  have he := (h₁.sub (h.trace_out.product h.trace_in)).half
  rw [show 4*B^2 = (2*(2*(B*B)) + 2*B*(2*B))/2 by ring]
  exact he

theorem mixed_bound : Two (fun x => mixed H (t,x)) (2*B^2) := by
  have h₁ := Two.sum₂ (fun j => ((h.out 0 j).product (h.incoming 1 j)).sub
    ((h.out 1 j).product (h.incoming 0 j)))
  rw [show 2*B^2 = 2*(B*B + B*B)/2 by ring]
  exact h₁.half

end Leaf
end Curvature.Optical.CutTrace
