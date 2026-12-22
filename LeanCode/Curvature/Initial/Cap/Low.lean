import Curvature.Initial.Cap.Shell
import Curvature.Weighted.WeakCalculus.Product

/-!
# Physical low norms on the normalized slice

Lemma 72.17, `st:a16-optical-cap:metric`. All multi-indices
arising from the first two metric derivatives and from the
second form through order one have weights at least one.
We sum the bounds for the three coordinate directions only after
forming the Euclidean gradient.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Cap
open Extension.Classical (Choices Setup X Sym eSym Matrix3 classicalPartial matrixField
  sumNorm)
open Annulus (CutoffInput Parameters)
open Weighted (JetIndex Index degree unweightedNorm)
open Parabolic.Graph (Field)
open Parabolic.Graph.Coefficient (directional_smooth directional_post)
open Sobolev (directional coordinateDirections classicalGradient axis)
open Mixed (unitIndex)
open Atoms.NormalizedWeights (scaleH scaleK)

theorem weighted_entry {u : X → Sym} (hu : ContDiff ℝ ∞ u) {s : ℕ} {δ : ℝ} (a : JetIndex s)
    (ht : 0 ≤ -δ - 3/2 + (degree a.val : ℝ)) :
    eLpNorm (classicalPartial a.val (matrixField u)) 2 volume ≤ sumNorm ⊤ s δ u := by
  rw [← Atoms.weightedSum_eq hu,Atoms.weightedSum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun b : JetIndex s => eLpNorm
    (fun z => (1 + ‖z‖) ^ (-δ - 3/2 + (degree b.val : ℝ)) • classicalPartial b.val u z)
    2 volume) (fun _ _ => zero_le) (Finset.mem_univ a))
  refine eLpNorm_mono fun x => ?_
  rw [matrix_partial hu,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow
    (le_add_of_nonneg_right (norm_nonneg _)) ht)

private theorem append_last (l : List X) (i : Fin 3) (f : Field) :
    directional (l++[axis i]) f = directional l (fun y => fderiv ℝ f y (axis i)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,directional,directional,ih]

theorem gradient_entry {f : Field} (hf : ContDiff ℝ ∞ f) (a : Index) (i : Fin 3) :
    (fun x => classicalPartial a (classicalGradient f) x i) =
      classicalPartial (a + unitIndex i) f := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Matrix3) i
  have he := directional_post L (gradient_smooth hf) (coordinateDirections a)
  have hc := (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl
    (coordinateDirections (a + unitIndex i)).length)).contDiffOn (s := univ)
  refine he.symm.trans ?_
  have h := Sobolev.directional_perm isOpen_univ hc le_rfl
    (Weighted.coordinateDirections_step a i)
  rw [append_last] at h
  exact funext fun x => (h (mem_univ x)).symm

theorem gradient_partial {u : X → Sym} (hu : ContDiff ℝ ∞ u) (a : JetIndex 1) :
    eLpNorm (classicalPartial a.val (classicalGradient (matrixField u))) 2 volume ≤
      3 * sumNorm ⊤ 2 (-1/2) u := by
  have hm := Extension.Classical.Interior.matrix_smooth hu
  let F := classicalPartial a.val (classicalGradient (matrixField u))
  have hi (i : Fin 3) : eLpNorm (fun x => F x i) 2 volume ≤ sumNorm ⊤ 2 (-1/2) u := by
    unfold F
    rw [gradient_entry hm]
    have hn : degree (a.val + unitIndex i) ≤ 2 := by
      rw [Weighted.degree_step]
      exact Nat.add_le_add_right (Weighted.mem_indices.mp a.property) _
    exact weighted_entry hu ⟨_,Weighted.mem_indices.mpr hn⟩ (by
      change 0 ≤ -(-1/2:ℝ) - 3/2 + degree (a.val + unitIndex i)
      rw [Weighted.degree_step,Nat.cast_add,Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) (degree a.val)])
  let G (i : Fin 3) (x : X) := ‖F x i‖
  have hc (i : Fin 3) : Continuous (G i) := by
    have hc : Continuous F := (directional_smooth (gradient_smooth hm) _).continuous
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Matrix3) i).continuous.comp hc).norm
  refine le_trans (b := eLpNorm (∑ i, G i) 2 volume) (eLpNorm_mono fun x => ?_) ?_
  · rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg fun i _ =>
      show 0 ≤ G i x from norm_nonneg _)]
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun i _ => norm_nonneg _)
    rw [Sobolev.gradient_norm_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  refine (eLpNorm_sum_le (fun i _ => (hc i).aestronglyMeasurable) (by norm_num)).trans ?_
  simp only [G,eLpNorm_norm]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq (by simp)

theorem low_gradient {u : X → Sym} (hu : ContDiff ℝ ∞ u) :
    unweightedNorm ⊤ 1 (classicalGradient (matrixField u)) ≤ 12 * sumNorm ⊤ 2 (-1/2) u := by
  let f := classicalGradient (matrixField u)
  have hf := gradient_smooth (Extension.Classical.Interior.matrix_smooth hu)
  have hc : Fintype.card (JetIndex 1) = 4 := (Weighted.jetIndex_card _).trans (by decide)
  have he (a : JetIndex 1) : Weighted.derivative ⊤ a.val f =ᵐ[volume] classicalPartial a.val f := by
    simpa only [Weighted.vol_top] using! WaveAtlas.Spatial.derivative_formula
      (V := ⊤) hf.contDiffOn a.val
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedSq,Weighted.vol_top]
  refine le_trans (b := ∑ _ : JetIndex 1, (3 * sumNorm ⊤ 2 (-1/2) u)^2)
    (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ zero_le
      ((eLpNorm_congr_ae (he a)).trans_le (gradient_partial hu a)) _) ?_
  rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat,mul_pow,mul_pow]
  rw [← mul_assoc]
  exact mul_le_mul_left (by norm_num : (4:ℝ≥0∞) * 3^2 ≤ 12^2) _

theorem low_tensor {u : X → Sym} (hu : ContDiff ℝ ∞ u) :
    unweightedNorm ⊤ 1 (matrixField u) ≤ 4 * sumNorm ⊤ 1 (-3/2) u := by
  have hc : Fintype.card (JetIndex 1) = 4 := (Weighted.jetIndex_card _).trans (by decide)
  refine (Annulus.Auxiliary.Cartesian.classical_bound
    (Extension.Classical.Interior.matrix_smooth hu) 1).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) fun a => fun _ =>
    weighted_entry hu (δ := -3/2) (s := 1) a (by
      linarith [Nat.cast_nonneg (α := ℝ) (degree a.val)])).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat]

def low (h l : Field) :=
  eLpNorm (α := NullMeasurableSpace X volume) (fun x => h x - 1) ⊤
    (volume : Measure X).completion +
    integer volume 1 (classicalGradient h) + integer volume 1 l

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

theorem low_bound : low D.h D.l ≤ ENNReal.ofReal (25 * p.W.C * D.d.η.toReal) := by
  have h₁ := low_gradient (D.physical.smooth.1.sub (contDiff_const (c := eSym)))
  rw [← physical_deviation D,WaveAtlas.Spatial.gradient_const] at h₁
  have h₂ := low_tensor D.physical.smooth.2
  rw [← D.l_eq] at h₂
  have h₃ : unweightedNorm ⊤ 1 (classicalGradient D.h) + unweightedNorm ⊤ 1 D.l ≤
      12 * Physical.sum 2 (scaleH D.w.g) (scaleK 1 D.w.k) := by
    rw [Physical.sum,mul_add]
    exact add_le_add h₁ (h₂.trans (mul_le_mul_left (by norm_num : (4:ℝ≥0∞) ≤ 12) _))
  have hC := zero_le_one.trans p.W.ge_one
  rw [low,Annulus.Defects.sup_completed D.physical_smooth.1,
    integer_global (gradient_smooth D.physical_smooth.1),integer_global D.physical_smooth.2,add_assoc]
  refine (add_le_add (Annulus.Defects.physical_sup D)
    (h₃.trans (mul_le_mul_right D.physical.low 12))).trans_eq ?_
  rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_toReal D.d.finite.ne,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 25 * p.W.C),ENNReal.ofReal_toReal D.d.finite.ne,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 25),ENNReal.ofReal_ofNat]
  ring

end Curvature.Initial.Cap
