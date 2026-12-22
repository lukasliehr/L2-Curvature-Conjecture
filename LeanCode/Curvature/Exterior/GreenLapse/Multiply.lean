import Curvature.Green.Energy

/-!
# Compact smooth multipliers on the Green energy space

In `st:fd094-1:green-lapse`, multiplying the common test sequence
approximating a value and its differential preserves convergence in
both norms. The derivative of the multiplier is in L³, so its product
with the L⁶ error converges to zero in L².
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure)
open Hilbert Hilbert.ManifoldEnergy

local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

theorem d_mul (hg : IsRiemannian I g) (a b : tests M) (x : M) :
    d hg (frame hg) (a.val * b.val) x =
      a.val x • d hg (frame hg) b.val x + b.val x • d hg (frame hg) a.val x := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  simp only [d,gradient,mvfderiv_mul ((smooth a).mdifferentiable (by simp) x)
    ((smooth b).mdifferentiable (by simp) x),map_add,map_smul]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

private theorem d_mem_three (hg : IsRiemannian I g) (b : tests M) :
    MemLp (d hg (frame hg) b.val) 3 (volumeMeasure hg) := by
  have hm : AEStronglyMeasurable (d hg (frame hg) b.val) (volumeMeasure hg) :=
    ((chain_tests hg (frame hg)).differential b).1
  refine ((Green.Energy.test_compact_covector b).length_mem hg 3).mono hm ?_
  filter_upwards with x
  rw [d_norm,Green.covectorLength_eq hg,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact le_rfl

variable {S : ℝ} {h : SobolevBound hg S}

/-- In the chosen orthonormal frame, with the same representative
of the energy element in both factors of the product rule. -/
theorem multiply (b : tests M) (u : Space h) :
    ∃ v : Space h, ⇑v.value =ᵐ[volumeMeasure hg] (fun x => b.val x * u.value x) ∧
      ⇑v.differential =ᵐ[volumeMeasure hg] (fun x =>
        b.val x • u.differential x + u.value x • d hg (frame hg) b.val x) := by
  let μ := volumeMeasure hg
  let D := differential hg (frame hg)
  let f : M → ℝ := u.value
  let A : M → X := u.differential
  letI : IsLocallyFiniteMeasure μ := (hg.toSmoothMetric.volumeMeasure_properties _).1
  haveI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hb : MemLp b.val ⊤ μ := (smooth b).continuous.memLp_of_hasCompactSupport (compact b)
  have hD : MemLp (D b) 3 μ := d_mem_three hg b
  have hf : MemLp f 6 μ := u.graph.value
  have ha : MemLp A 2 μ := u.graph.differential
  obtain ⟨t,ht,ht'⟩ := u.graph.approx
  let w : ℕ → tests M := fun n =>
    ⟨b.val * (t n).val,(smooth b).mul (smooth (t n)),(compact b).mul_right⟩
  apply (EnergySpace.graph_iff (data hg (frame hg) h)).mp
  change EnergyGraph μ (tests M) D (b.val * f) (b.val • A + f • D b)
  refine ⟨hf.mul hb,(ha.smul hb).add (hD.smul hf),w,?_,?_⟩
  · have H := ENNReal.Tendsto.const_mul (a := eLpNorm b.val ⊤ μ) ht (.inr hb.2.ne)
    rw [mul_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) ?_
    intro n
    change eLpNorm (b.val * (t n).val - b.val * f) 6 μ ≤ _
    rw [← mul_sub]
    exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 6
      (((chain_tests hg (frame hg)).value (t n)).sub hf).1 b.val
  · have H := (ENNReal.Tendsto.const_mul (a := eLpNorm b.val ⊤ μ) ht' (.inr hb.2.ne)).add
      (ENNReal.Tendsto.mul_const (b := eLpNorm (D b) 3 μ) ht (.inr hD.2.ne))
    rw [mul_zero,zero_mul,add_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) ?_
    intro n
    have he : D (w n) - (b.val • A + f • D b) =
        b.val • (D (t n) - A) + ((t n).val - f) • D b := by
      funext x
      rw [Pi.sub_apply,show D (w n) x = _ from d_mul hg b (t n) x]
      change b.val x • D (t n) x + (t n).val x • D b x - (b.val x • A x + f x • D b x) =
        b.val x • (D (t n) x - A x) + ((t n).val x - f x) • D b x
      rw [smul_sub,sub_smul]
      abel
    have hv := ((chain_tests hg (frame hg)).value (t n)).sub hf
    have hd := ((chain_tests hg (frame hg)).differential (t n)).sub ha
    change eLpNorm (D (w n) - (b.val • A + f • D b)) 2 μ ≤ _
    rw [he]
    refine (eLpNorm_add_le (hb.1.smul hd.1) (hv.1.smul hD.1) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
    exact add_le_add (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hd.1 b.val)
      (eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 3) (r := 2) hD.1 hv.1)

/-- The product rule as an identity of geometric covectors. -/
theorem multiply_covector (b : tests M) (u : Space h) :
    ∃ v : Space h, ⇑v.value =ᵐ[volumeMeasure hg] (fun x => b.val x * u.value x) ∧
      ∀ᵐ x ∂volumeMeasure hg, covector v x =
        b.val x • covector u x + u.value x • mvfderiv I b.val x := by
  obtain ⟨v,hv,hd⟩ := multiply b u
  refine ⟨v,hv,?_⟩
  filter_upwards [hd] with x hx
  have he : evaluate hg (frame hg) x (d hg (frame hg) b.val x) = mvfderiv I b.val x :=
    ContinuousLinearMap.ext (evaluate_d hg (frame hg) b.val x)
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  rw [← he,covector,hx,covector]
  simp only [evaluate,map_add,map_smul]

end Curvature.Exterior.GreenLapse
