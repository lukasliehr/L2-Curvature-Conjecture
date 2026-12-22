import Curvature.Optical.ShortNull.Comparison
import Curvature.Optical.ShortNull.Leaf
import Curvature.Optical.ShortNull.Trace.Flat

/-!
# The uniform trace from a slice to a section

Lemma `st:short-null:trace`. In a leaf chart the values and the gradient of a classical
function are comparable with the constants `C^(3/4)` and `C^(5/4)`. The restriction to a level
of the scalar is the trace on a coordinate plane, and the restricted chart is a surface chart
with the same constant. The bounds are stated for extended norms, so they hold for every
classical function. Finite norms of f and df give a restriction in the space of order one half.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull.LeafChart
open Heat.Plane (X)
open CoordinateDensity (differentialLength)
open Sobolev (classicalGradient S₃)
open Fourier.GraphTrace (fourCost)

variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [IsManifold J ∞ N]
    {g : BilinearField J N} {w : N → ℝ} {C : ℝ} (Φ : LeafChart J g w C)
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] {𝕂 : Type*} [RCLike 𝕂]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The size `‖f‖_{L²(Σ)} + ‖df‖_{L²(Σ)}`. -/
def size (f : N → 𝕂) : ℝ≥0∞ :=
  eLpNorm f 2 (Φ.riemannian.volumeMeasure b) +
    eLpNorm (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b)

private theorem complexify_gradient {F : EuclideanSpace ℝ (Fin 3) → 𝕂} (hF : ContDiff ℝ 1 F)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖classicalGradient (complexify F) x‖ = ‖classicalGradient F x‖ := by
  have hd : fderiv ℝ (complexify F) x = (RCLike.map 𝕂 ℂ).comp (fderiv ℝ F x) :=
    ((RCLike.map 𝕂 ℂ).hasFDerivAt.comp x
      (hF.differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => ?_)
  change ‖fderiv ℝ (complexify F) x _‖ ^ 2 = ‖fderiv ℝ F x _‖ ^ 2
  rw [hd]
  exact congrArg (· ^ 2) (norm_map _)

variable {f : N → 𝕂} (hf : ContMDiff J 𝓘(ℝ,𝕂) 1 f)

include hf in
/-- The size of the function in the Cartesian coordinates of the leaf chart. -/
theorem chart_size : ContDiff ℝ 1 (complexify (f ∘ Φ.cartesian)) ∧
    eLpNorm (complexify (f ∘ Φ.cartesian)) 2 volume ≤
      ENNReal.ofReal (C ^ (3/4:ℝ)) * eLpNorm f 2 (Φ.riemannian.volumeMeasure b) ∧
    eLpNorm (classicalGradient (complexify (f ∘ Φ.cartesian))) 2 volume ≤
      ENNReal.ofReal (C ^ (5/4:ℝ)) *
        eLpNorm (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b) := by
  have hF : ContDiff ℝ 1 (f ∘ Φ.cartesian) :=
    contMDiff_iff_contDiff.mp (hf.comp (Φ.cartesian.contMDiff.of_le (by simp)))
  refine ⟨(RCLike.map 𝕂 ℂ).contDiff.comp hF,?_,?_⟩
  · rw [eLpNorm_complexify]
    refine (CoordinateDensity.eLpNorm_comp_le Φ.riemannian Φ.cartesian b Φ.one_le Φ.comparable
      f 2).trans_eq ?_
    norm_num
  · rw [eLpNorm_congr_norm_ae (.of_forall (complexify_gradient hF))]
    refine (CoordinateDensity.gradient_eLpNorm_le Φ.riemannian Φ.cartesian b Φ.one_le
      Φ.comparable (hf.mdifferentiable one_ne_zero) 2).trans_eq ?_
    norm_num

private theorem flat_bounds (hf : ContMDiff J 𝓘(ℝ,𝕂) 1 f) (hM : Φ.size b f < ⊤) (v : ℝ) :
    flatHalf (fun y : X => f (Φ.map (v,y))) ≤
        ENNReal.ofReal (2^(-(1/2:ℝ)) * C ^ (5/4:ℝ)) * Φ.size b f ∧
      eLpNorm (fun y : X => f (Φ.map (v,y))) 2 volume ≤
        ENNReal.ofReal (2^(-(1/2:ℝ)) * C ^ (5/4:ℝ)) * Φ.size b f ∧
      eLpNorm (fun y : X => f (Φ.map (v,y))) 4 volume ≤
        ENNReal.ofReal (fourCost * C ^ (5/4:ℝ)) * Φ.size b f := by
  obtain ⟨hG,h₀,h₁⟩ := Φ.chart_size b hf
  have hc : 0 < C := zero_lt_one.trans_le Φ.one_le
  obtain ⟨hf₀,hf₁⟩ := ENNReal.add_lt_top.mp hM
  have hs : eLpNorm (complexify (f ∘ Φ.cartesian)) 2 volume +
      eLpNorm (classicalGradient (complexify (f ∘ Φ.cartesian))) 2 volume ≤
        ENNReal.ofReal (C ^ (5/4:ℝ)) * Φ.size b f := by
    rw [size,mul_add]
    refine add_le_add (h₀.trans ?_) h₁
    gcongr
    · exact Φ.one_le
    · norm_num
  have ht := flat_trace hG
    ⟨hG.continuous.aestronglyMeasurable,h₀.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₀)⟩
    ⟨(Sobolev.classicalGradient_continuous hG).aestronglyMeasurable,
      h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₁)⟩ v
  have he : (fun y : X => complexify (f ∘ Φ.cartesian) (prependTime 2 (v,y))) =
      complexify (fun y : X => f (Φ.map (v,y))) := funext fun y =>
    congrArg (fun q => RCLike.map 𝕂 ℂ (f q)) (Φ.cartesian_apply (v,y))
  have hh : flatHalf (complexify (fun y : X => f (Φ.map (v,y)))) =
      flatHalf (fun y : X => f (Φ.map (v,y))) := by
    rw [← half_eq_flatHalf euclideanPlane,half_complexify,half_eq_flatHalf]
  rw [he,hh,eLpNorm_complexify (fun y : X => f (Φ.map (v,y))) 2,
    eLpNorm_complexify (fun y : X => f (Φ.map (v,y))) 4] at ht
  have hk := ht.1.trans (mul_le_mul_right hs _)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)] at hk
  have hk' := ht.2.2.trans (mul_le_mul_right hs _)
  rw [← mul_assoc,← ENNReal.ofReal_mul Fourier.GraphTrace.fourCost_pos.le] at hk'
  exact ⟨hk,ht.2.1.trans hk,hk'⟩

include hf in
/-- The four trace bounds with `M = ‖f‖_{L²(Σ)} + ‖df‖_{L²(Σ)}` and `P_v = w⁻¹(v)`. -/
theorem trace_bounds (v : ℝ) :
    (Φ.chart v).half f ≤ ENNReal.ofReal (2^(-(1/2:ℝ)) * C ^ (9/4:ℝ)) * Φ.size b f ∧
    eLpNorm f 2 (Φ.chart v).area ≤ ENNReal.ofReal (2^(-(1/2:ℝ)) * C ^ (7/4:ℝ)) * Φ.size b f ∧
    flatHalf (fun y : X => f (Φ.map (v,y))) ≤
      ENNReal.ofReal (2^(-(1/2:ℝ)) * C ^ (5/4:ℝ)) * Φ.size b f ∧
    eLpNorm f 4 (Φ.chart v).area ≤
      ENNReal.ofReal ((4 * S₃^3)^(1/4:ℝ) * C ^ (3/2:ℝ)) * Φ.size b f := by
  have hc : 0 < C := zero_lt_one.trans_le Φ.one_le
  have hF : 0 < (4 * S₃^3)^(1/4:ℝ) := Fourier.GraphTrace.fourCost_pos
  rcases eq_top_or_lt_top (Φ.size b f) with hM | hM
  · have h (a : ℝ) (ha : 0 < a) : ENNReal.ofReal a * Φ.size b f = ⊤ := by
      rw [hM,ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne']
    rw [h _ (by positivity),h _ (by positivity),h _ (by positivity),h _ (by positivity)]
    exact ⟨le_top,le_top,le_top,le_top⟩
  obtain ⟨h₁,h₂,h₃⟩ := Φ.flat_bounds b hf hM v
  have key {x y : ℝ≥0∞} {a c s r : ℝ} (hx : x ≤ ENNReal.ofReal (C ^ a) * y)
      (hy : y ≤ ENNReal.ofReal (s * C ^ c) * Φ.size b f) (hr : a + c = r) :
      x ≤ ENNReal.ofReal (s * C ^ r) * Φ.size b f := by
    refine (hx.trans (mul_le_mul_right hy _)).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← hr,Real.rpow_add hc]
    ring_nf
  refine ⟨key (a := 1) ?_ h₁ (by norm_num),key (a := 1/2) ?_ h₂ (by norm_num),h₁,
    key (a := 1/4) ?_ h₃ (by norm_num)⟩
  · rw [Real.rpow_one]
    exact half_le (Φ.chart v).plane _
  · refine ((Φ.chart v).eLpNorm_comparison f 2).1.trans_eq ?_
    norm_num
    rfl
  · refine ((Φ.chart v).eLpNorm_comparison f 4).1.trans_eq ?_
    norm_num
    rfl

include hf in
/-- The classical restriction represents an element of `H^(1/2)(P_v)`. -/
theorem trace_mem (h₀ : eLpNorm f 2 (Φ.riemannian.volumeMeasure b) < ⊤)
    (h₁ : eLpNorm (differentialLength g f) 2 (Φ.riemannian.volumeMeasure b) < ⊤) (v : ℝ) :
    (Φ.chart v).half f < ⊤ ∧ MemLp f 2 (Φ.chart v).area ∧ MemLp f 4 (Φ.chart v).area ∧
      flatHalf (fun y : X => f (Φ.map (v,y))) < ⊤ := by
  have hM : Φ.size b f < ⊤ := ENNReal.add_lt_top.mpr ⟨h₀,h₁⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Φ.trace_bounds b hf v
  have h (a : ℝ) : ENNReal.ofReal a * Φ.size b f < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM
  exact ⟨h₁.trans_lt (h _),⟨hf.continuous.aestronglyMeasurable,h₂.trans_lt (h _)⟩,
    ⟨hf.continuous.aestronglyMeasurable,h₄.trans_lt (h _)⟩,h₃.trans_lt (h _)⟩

end Curvature.Optical.ShortNull.LeafChart
