import Curvature.Restart.Completed.Distributions
import Curvature.Wave.CoordinateMetric
import Curvature.Wave.ReductionCoefficients
import Curvature.Einstein.Matrix

/-!
# The wave operator and first-order systems on distributions

For `st:fd160-1:normal-system`. Smooth functions on an open set act on distributions compatibly
with sums and products. The divergence formula `ρ⁻¹∂_μ(ρg^{μν}∂_νu)` of a smooth Lorentz matrix
field and a symmetric system with smooth blocks are read with distributional derivatives and
smooth multiplication, for real or complex values.
-/

open Matrix MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Wave.Normal

open CoordinateMetric (Mat)
open Restart.Completed (mulTest mulTest_apply mulDist mulDist_apply)

section Multiplication

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Opens V} {a b : V → ℝ}

omit [FiniteDimensional ℝ V] in
theorem mulTest_congr (ha : ContDiffOn ℝ ∞ a O) (hb : ContDiffOn ℝ ∞ b O) (h : EqOn a b O)
    (ψ : 𝓓(O, ℝ)) : mulTest ha ψ = mulTest hb ψ := by
  ext x
  rw [mulTest_apply,mulTest_apply]
  by_cases hx : x ∈ O
  · rw [h hx]
  · rw [image_eq_zero_of_notMem_tsupport fun ht => hx (ψ.tsupport_subset ht),mul_zero,mul_zero]

theorem mulDist_congr (ha : ContDiffOn ℝ ∞ a O) (hb : ContDiffOn ℝ ∞ b O) (h : EqOn a b O)
    (T : 𝓓'(O, F)) : mulDist ha T = mulDist hb T := by
  ext ψ
  rw [mulDist_apply,mulDist_apply,mulTest_congr ha hb h]

theorem mulDist_zero (ha : ContDiffOn ℝ ∞ a O) (h : ∀ x ∈ O, a x = 0) (T : 𝓓'(O, F)) :
    mulDist ha T = 0 := by
  ext ψ
  rw [mulDist_apply,show mulTest ha ψ = 0 from ?_,map_zero]
  · rfl
  · rw [mulTest_congr ha contDiffOn_const h]
    ext x
    exact zero_mul _

theorem mulDist_one (ha : ContDiffOn ℝ ∞ a O) (h : ∀ x ∈ O, a x = 1) (T : 𝓓'(O, F)) :
    mulDist ha T = T := by
  ext ψ
  rw [mulDist_apply,mulTest_congr ha contDiffOn_const h]
  congr 1
  ext x
  exact one_mul _

theorem mulDist_neg (ha : ContDiffOn ℝ ∞ a O) (hb : ContDiffOn ℝ ∞ b O)
    (h : ∀ x ∈ O, a x = -b x) (T : 𝓓'(O, F)) : mulDist ha T = -mulDist hb T := by
  ext ψ
  change T (mulTest ha ψ) = -T (mulTest hb ψ)
  rw [← map_neg,mulTest_congr ha hb.neg h]
  congr 1
  ext x
  exact neg_mul _ _

theorem mulDist_sum {ι : Type*} (s : Finset ι) {c : ι → V → ℝ} (ha : ContDiffOn ℝ ∞ a O)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) O) (h : ∀ x ∈ O, a x = ∑ i ∈ s, c i x) (T : 𝓓'(O, F)) :
    mulDist ha T = ∑ i ∈ s, mulDist (hc i) T := by
  ext ψ
  have he : (∑ i ∈ s, mulDist (hc i) T) ψ = ∑ i ∈ s, T (mulTest (hc i) ψ) :=
    map_sum (AddMonoidHom.mk' (fun S : 𝓓'(O, F) => S ψ) fun _ _ => rfl) _ _
  rw [he,mulDist_apply,← map_sum,mulTest_congr ha (ContDiffOn.sum fun i _ => hc i) h]
  congr 1
  ext x
  rw [mulTest_apply,Finset.sum_mul]
  exact (map_sum (AddMonoidHom.mk' (fun f : 𝓓(O, ℝ) => f x) fun _ _ => rfl)
    (fun i => mulTest (hc i) ψ) s).symm

theorem mulDist_mul (ha : ContDiffOn ℝ ∞ a O) (hb : ContDiffOn ℝ ∞ b O) (T : 𝓓'(O, F)) :
    mulDist ha (mulDist hb T) = mulDist (ha.mul hb) T := by
  ext ψ
  simp only [mulDist_apply]
  congr 1
  ext x
  simp only [mulTest_apply]
  ring

end Multiplication

variable {d q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Opens (Point d)}

/-- The coordinate directions, with time first. -/
def direction (i : Fin (d+1)) : Point d :=
  Fin.cases (1,0) (fun j => (0,EuclideanSpace.single j 1)) i

section Box

/-- A smooth Lorentzian matrix field on an open set of coordinates. -/
structure MetricOn (G : Point d → Mat (d+1)) (O : Opens (Point d)) : Prop where
  smooth : ContDiffOn ℝ ∞ G O
  lorentz : ∀ p ∈ O, CoordinateMetric.Lorentz (G p)

namespace MetricOn

variable {G : Point d → Mat (d+1)} (h : MetricOn G O)
include h

theorem density_pos {p : Point d} (hp : p ∈ O) : 0 < CoordinateMetric.ρ (G p) :=
  CoordinateMetric.density_pos (h.lorentz p hp)

theorem smooth_density : ContDiffOn ℝ ∞ (fun p => CoordinateMetric.ρ (G p)) O := by
  have hd : ContDiffOn ℝ ∞ (fun p => (G p).det) O := by
    simp only [Matrix.det_apply]
    refine ContDiffOn.sum fun σ _ => ?_
    have hp : ContDiffOn ℝ ∞ (fun p => ∏ i, G p (σ i) i) O := contDiffOn_prod fun i _ =>
      (Matrix.entryLinearMap ℝ ℝ (σ i) i).toContinuousLinearMap.contDiff.comp_contDiffOn h.smooth
    exact (hp.const_smul ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr fun p _ => by
      rw [Units.smul_def,zsmul_eq_mul,smul_eq_mul]
  refine (hd.neg.sqrt fun p hp => (neg_pos.mpr (h.lorentz p hp).det_neg).ne').congr fun p hp => ?_
  rw [CoordinateMetric.ρ,abs_of_neg (h.lorentz p hp).det_neg]

theorem smooth_inv_density : ContDiffOn ℝ ∞ (fun p => (CoordinateMetric.ρ (G p))⁻¹) O :=
  h.smooth_density.inv fun _ hp => (h.density_pos hp).ne'

theorem smooth_coefficient (i j : Fin (d+1)) :
    ContDiffOn ℝ ∞ (fun p => CoordinateMetric.ρ (G p) * (G p)⁻¹ i j) O :=
  h.smooth_density.mul
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp_contDiffOn
      ((Einstein.matrix_inverse_smooth (Fin (d+1))).2.1.comp h.smooth
        fun p hp => (h.lorentz p hp).det_neg.ne))

/-- The divergence `∂_μ(ρg^{μν}∂_νu)` of a distribution. -/
def divergence (u : 𝓓'(O, F)) : 𝓓'(O, F) := ∑ i, ∂_{direction i}
  (∑ j, mulDist (h.smooth_coefficient i j) (∂_{direction j} u : 𝓓'(O, F)) : 𝓓'(O, F))

/-- The wave operator `□u = ρ⁻¹∂_μ(ρg^{μν}∂_νu)` on distributions. -/
def box (u : 𝓓'(O, F)) : 𝓓'(O, F) := mulDist h.smooth_inv_density (h.divergence u)

theorem density_box (u : 𝓓'(O, F)) : mulDist h.smooth_density (h.box u) = h.divergence u := by
  rw [box,mulDist_mul]
  exact mulDist_one _ (fun p hp => mul_inv_cancel₀ (h.density_pos hp).ne') _

end MetricOn
end Box

section First

/-- Blocks which are smooth on an open set. -/
structure SmoothOn (S : System d q) (O : Opens (Point d)) : Prop where
  A₀ : ContDiffOn ℝ ∞ S.A₀ O
  A : ∀ j, ContDiffOn ℝ ∞ (S.A j) O
  B : ContDiffOn ℝ ∞ S.B O

/-- The entries of an operator in the standard basis. -/
def entry (A : Operator q) (i j : Fin q) : ℝ := A (EuclideanSpace.single j 1) i

theorem smooth_entries {A : Point d → Operator q} (h : ContDiffOn ℝ ∞ A O) (i j : Fin q) :
    ContDiffOn ℝ ∞ (fun p => entry (A p) i j) O :=
  (EuclideanSpace.proj i : Eucl q →L[ℝ] ℝ).contDiff.comp_contDiffOn (h.clm_apply contDiffOn_const)

/-- Multiplication of an array of distributions by a smooth matrix field. -/
def act {A : Point d → Operator q} (h : ContDiffOn ℝ ∞ A O) (U : Fin q → 𝓓'(O, F)) (i : Fin q) :
    𝓓'(O, F) := ∑ j, mulDist (smooth_entries h i j) (U j)

/-- The equation `A⁰∂_tU + Aʲ∂_jU + BU = G` for arrays of distributions, row by row. -/
def Weak {S : System d q} (h : SmoothOn S O) (U G : Fin q → 𝓓'(O, F)) : Prop :=
  ∀ i, act h.A₀ (fun j => ∂_{direction (d := d) 0} (U j)) i +
    ∑ k : Fin d, act (h.A k) (fun j => ∂_{direction k.succ} (U j)) i + act h.B U i = G i

end First
end Curvature.Wave.Normal
