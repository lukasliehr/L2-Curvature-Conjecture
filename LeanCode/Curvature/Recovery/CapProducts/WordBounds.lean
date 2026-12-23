import Curvature.Recovery.CapSetting
import Curvature.Recovery.Order.LeafCalculus

/-!
# Sobolev bounds for a scalar entry

Lemma `st:fd177-1:word-bounds`. The first bound is the first inequality (b) of the cap setting. The
second one interpolates between the exponents two and six. For the supremum the first inequality is
applied to the three frame derivatives, which are in `L²` with their gradients.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Connection (Setting)
open Green (covectorLength)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian (along along_le along_smooth length_along length_continuous second
  second_continuous second_eq)

/-- The norm at the exponent three lies between those at two and six. -/
theorem norm_three {N : Type*} [MeasurableSpace N] (μ : Measure N) {z : N → ℝ}
    (hz : Measurable z) :
    eLpNorm z 3 μ ≤ eLpNorm z 2 μ ^ (1/2:ℝ) * eLpNorm z 6 μ ^ (1/2:ℝ) := by
  have h := Leafwise.size_three_le (Y := fun _ : Unit => N) (μ := fun _ => μ)
    (f := fun y => ‖z y.2‖ₑ) (fun _ => hz.enorm) ()
  simpa only [Leafwise.size,eLpNorm_enorm] using h

section Leaf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {b : BilinearField 𝓘(ℝ,X) N}
  {hb : IsRiemannian 𝓘(ℝ,X) b} {F : LeafInverse.Frame b} {CS CH : ℝ} {z : N → ℝ}

/-- The scalar Sobolev bounds on a leaf with the inequalities (b). -/
theorem leaf_word_bounds (h : CapInequalities hb F CS CH) (hS : 0 ≤ CS)
    (hz : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ z)
    (hq : ∃ q : ℝ≥0∞, 1 ≤ q ∧ q < ⊤ ∧ MemLp z q (volumeMeasure hb))
    (hd : MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) z)) 2 (volumeMeasure hb)) :
    eLpNorm z 6 (volumeMeasure hb) ≤ ENNReal.ofReal CS * slope hb 2 z ∧
    (MemLp z 2 (volumeMeasure hb) → eLpNorm z 3 (volumeMeasure hb) ≤
      ENNReal.ofReal (CS ^ (1/2:ℝ)) *
        (eLpNorm z 2 (volumeMeasure hb) * slope hb 2 z) ^ (1/2:ℝ)) ∧
    (MemLp (second F z) 2 (volumeMeasure hb) → eLpNorm z ⊤ (volumeMeasure hb) ≤
      ENNReal.ofReal (CS ^ 2) *
        (slope hb 2 z + 3 * eLpNorm (second F z) 2 (volumeMeasure hb))) := by
  have h₆ := h.embedding z hz hq hd
  have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
  refine ⟨h₆,fun _ => ?_,fun h₂ => ?_⟩
  · refine (norm_three _ hz.continuous.measurable).trans ?_
    calc _ ≤ eLpNorm z 2 (volumeMeasure hb) ^ (1/2:ℝ) *
          (ENNReal.ofReal CS * slope hb 2 z) ^ (1/2:ℝ) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow h₆ hhalf) _
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf,ENNReal.mul_rpow_of_nonneg _ _ hhalf,
            ENNReal.ofReal_rpow_of_nonneg hS hhalf]
          ring
  -- the three frame derivatives and their gradients
  · have hs (i : Fin 3) := along_smooth F hb hz i
    have hm (i : Fin 3) : MemLp (along F i z) 2 (volumeMeasure hb) :=
      hd.mono (hs i).continuous.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,Real.norm_of_nonneg (LeafInverse.Frame.length_nonneg _ x)]
        exact along_le F hb z i x)
    have hle (i : Fin 3) (x : N) :
        ‖covectorLength b (mvfderiv 𝓘(ℝ,X) (along F i z)) x‖ ≤ ‖second F z x‖ := by
      rw [Real.norm_of_nonneg (LeafInverse.Frame.length_nonneg _ x),
        Real.norm_of_nonneg (LeafHessian.second_nonneg F z x),length_along F hb,second_eq]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => Finset.single_le_sum
        (f := fun i => along F k (along F i z) x ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
    have hg (i : Fin 3) := h₂.mono (length_continuous hb (hs i)).aestronglyMeasurable
      (ae_of_all _ (hle i))
    have hsix (i : Fin 3) : eLpNorm (along F i z) 6 (volumeMeasure hb) ≤
        ENNReal.ofReal CS * eLpNorm (second F z) 2 (volumeMeasure hb) :=
      (h.embedding _ (hs i) ⟨2,by norm_num,by norm_num,hm i⟩ (hg i)).trans
        (mul_le_mul_right (eLpNorm_mono (hle i)) _)
    have hslope : slope hb 6 z ≤
        3 * (ENNReal.ofReal CS * eLpNorm (second F z) 2 (volumeMeasure hb)) := by
      refine (extended_sum (by norm_num) (a := fun i x => ‖along F i z x‖)
        (fun i => (hs i).continuous.norm.aestronglyMeasurable) (ae_of_all _ fun x => ?_)).trans ?_
      · rw [Real.norm_of_nonneg (LeafInverse.Frame.length_nonneg _ x),length_along F hb]
        exact Strategy.norm_le_sum fun i => along F i z x
      · simp only [eLpNorm_norm]
        refine (Finset.sum_le_sum fun i _ => hsix i).trans_eq ?_
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rfl
    have hfin (a : ℝ≥0∞) (ha : a < ⊤) : ENNReal.ofReal CS * a < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha
    have hz₆ : MemLp z 6 (volumeMeasure hb) :=
      ⟨hz.continuous.aestronglyMeasurable,h₆.trans_lt (hfin _ hd.2)⟩
    have hd₆ : MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) z)) 6 (volumeMeasure hb) :=
      ⟨(length_continuous hb hz).aestronglyMeasurable,
        hslope.trans_lt (ENNReal.mul_lt_top (by norm_num) (hfin _ h₂.2))⟩
    refine (h.bounded z hz hz₆ hd₆).trans ?_
    calc _ ≤ ENNReal.ofReal CS * (ENNReal.ofReal CS * slope hb 2 z +
          3 * (ENNReal.ofReal CS * eLpNorm (second F z) 2 (volumeMeasure hb))) :=
          mul_le_mul_right (add_le_add h₆ hslope) _
      _ = _ := by
          rw [ENNReal.ofReal_pow hS]
          ring

end Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {η L CS CH : ℝ}

/-- **Lemma** `st:fd177-1:word-bounds`. For a smooth function `z` on a cap with `z ∈ L^q` for some
`1 ≤ q < ∞` and `dz ∈ L²` one has `‖z‖₆ ≤ C_S ‖dz‖₂`, for `z ∈ L²` also
`‖z‖₃ ≤ C_S^(1/2) (‖z‖₂ ‖dz‖₂)^(1/2)`, and for `d²z ∈ L²` also
`‖z‖_∞ ≤ C_S² (‖dz‖₂ + 3 ‖d²z‖₂)`. -/
theorem word_bounds (h : CapSetting P B η L CS CH) (s : P.J) {z : X → ℝ}
    (hz : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ z) {q : ℝ} (hq : 1 ≤ q)
    (hzq : MemLp z (ENNReal.ofReal q) (volumeMeasure (C.spatial (P.slab.level s))))
    (hd : MemLp (covectorLength (inducedField 𝓘(ℝ,X) I (P.leaf s) g) (mvfderiv 𝓘(ℝ,X) z)) 2
      (volumeMeasure (C.spatial (P.slab.level s)))) :
    eLpNorm z 6 (volumeMeasure (C.spatial (P.slab.level s))) ≤
      ENNReal.ofReal CS * slope (C.spatial (P.slab.level s)) 2 z ∧
    (MemLp z 2 (volumeMeasure (C.spatial (P.slab.level s))) →
      eLpNorm z 3 (volumeMeasure (C.spatial (P.slab.level s))) ≤ ENNReal.ofReal (CS ^ (1/2:ℝ)) *
        (eLpNorm z 2 (volumeMeasure (C.spatial (P.slab.level s))) *
          slope (C.spatial (P.slab.level s)) 2 z) ^ (1/2:ℝ)) ∧
    (MemLp (second (spatialFrame C (P.slab.level s)) z) 2
        (volumeMeasure (C.spatial (P.slab.level s))) →
      eLpNorm z ⊤ (volumeMeasure (C.spatial (P.slab.level s))) ≤ ENNReal.ofReal (CS ^ 2) *
        (slope (C.spatial (P.slab.level s)) 2 z +
          3 * eLpNorm (second (spatialFrame C (P.slab.level s)) z) 2
            (volumeMeasure (C.spatial (P.slab.level s))))) :=
  leaf_word_bounds (h.scalar s) (zero_le_one.trans h.one_le_S) hz
    ⟨ENNReal.ofReal q,ENNReal.one_le_ofReal.mpr hq,ENNReal.ofReal_lt_top,hzq⟩ hd

end Curvature.Recovery.CapProducts
