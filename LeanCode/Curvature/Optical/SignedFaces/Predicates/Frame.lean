import Curvature.LeafInverse.Rotation
import Curvature.Optical.Section.Critical.MixedTensor

/-!
# Tensors with smooth components in an orthonormal frame

A tensor field of any mixed valence is smooth when its components in a smooth orthonormal frame are
smooth. The change to coordinate components uses the frame fields and their metric duals only. The
length of a finite array of tensors with square sums satisfies the pointwise estimate of the
section traces. Both facts are used for the arrays of (H3) in `st:fd149-2:predicates`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Section.Critical

open Atlas Tensor

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ M]
    {g : BilinearField 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) M} {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {r s : ℕ}

omit [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ M] [Fintype κ] [DecidableEq κ] in
private theorem vector_part {p : M} {χ : OpenPartialHomeomorph M X}
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (b : Basis ι ℝ X)
    (e : ∀ p : M, Basis κ ℝ (TangentSpace I p)) (a : ι) (i : κ) :
    transition (e p) (coordinateBasis hχ hp b) a i =
      b.dualBasis a (vectorCoords χ (fun p => e p i) (χ p)) := by
  rw [Tensor.transition_apply,dual_coordinateBasis,vectorCoords_apply hχ hp]
  rfl

omit [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ M] [Fintype ι] [DecidableEq ι] in
private theorem dual_part {p : M} {χ : OpenPartialHomeomorph M X}
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (b : Basis ι ℝ X)
    {e : ∀ p : M, Basis κ ℝ (TangentSpace I p)}
    (ho : ∀ p i j, g p (e p i) (e p j) = if i = j then 1 else 0) (k : κ) (a : ι) :
    transition (coordinateBasis hχ hp b) (e p) k a =
      coefficients χ g (χ p) (vectorCoords χ (fun p => e p k) (χ p)) (b a) := by
  rw [Tensor.transition_apply,vectorCoords_apply hχ hp,coefficients_apply hχ hp,
    ContinuousLinearEquiv.symm_apply_apply,← coordinateBasis_apply hχ hp]
  generalize coordinateBasis hχ hp b a = v
  have hv := congrArg (g p (e p k)) ((e p).sum_repr v)
  rw [map_sum] at hv
  simp only [map_smul,ho,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] at hv
  exact ((e p).dualBasis_apply k v).trans hv

/-- Smooth components in a smooth orthonormal frame give a smooth tensor field. -/
theorem regular_of_frame (hg : SmoothMetric I g) {e : ∀ p : M, Basis κ ℝ (TangentSpace I p)}
    (ho : ∀ p i j, g p (e p i) (e p j) = if i = j then 1 else 0)
    (he : ∀ i, SmoothField I fun p => e p i) {F : Field X M r s}
    (hF : ∀ w, ContMDiff I 𝓘(ℝ,ℝ) ∞ fun p => components (e p) r s (F p) w)
    (b : Basis ι ℝ (EuclideanSpace ℝ (Fin 3))) : RegularOn b ∞ F univ := by
  intro χ hχ P Q
  rw [preimage_univ,inter_univ]
  have hE (i : κ) : ContDiffOn ℝ ∞ (vectorCoords χ fun p => e p i) χ.target := by
    have h := vectorCoords_regularOn (k := ∞) hχ (by simp) isOpen_univ
      (LeafInverse.smoothField_section (he i)).contMDiffOn
    rwa [preimage_univ,inter_univ] at h
  have hc : ContDiffOn ℝ ∞ (coefficients χ g) χ.target :=
    (hg.chart_metric hχ).smooth
  have h₁ (a : ι) (i : κ) : ContDiffOn ℝ ∞
      (fun z => b.dualBasis a (vectorCoords χ (fun p => e p i) z)) χ.target :=
    (LinearMap.toContinuousLinearMap (b.dualBasis a)).contDiff.comp_contDiffOn (hE i)
  have h₂ (k : κ) (a : ι) : ContDiffOn ℝ ∞
      (fun z => coefficients χ g z (vectorCoords χ (fun p => e p k) z) (b a)) χ.target :=
    ((hc.clm_apply (hE k)).clm_apply contDiffOn_const)
  have h₃ (w : Index κ r s) : ContDiffOn ℝ ∞
      (fun z => components (e (χ.symm z)) r s (F (χ.symm z)) w) χ.target :=
    ((hF w).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ)).contDiffOn
  have h : ContDiffOn ℝ ∞ (fun z => ∑ A : Fin r → κ, ∑ B : Fin s → κ,
      (∏ i, b.dualBasis (P i) (vectorCoords χ (fun p => e p (A i)) z)) *
        (∏ j, coefficients χ g z (vectorCoords χ (fun p => e p (B j)) z) (b (Q j))) *
          components (e (χ.symm z)) r s (F (χ.symm z)) (A,B)) χ.target :=
    ContDiffOn.sum fun A _ => ContDiffOn.sum fun B _ =>
      ((contDiffOn_prod fun i _ => h₁ (P i) (A i)).mul
        (contDiffOn_prod fun j _ => h₂ (B j) (Q j))).mul (h₃ (A,B))
  refine h.congr fun z hz => ?_
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hz
  rw [inChart_apply b hχ hp,components_transition (e p) (coordinateBasis hχ hp b) (F p) P Q,
    χ.left_inv hp]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ => vector_part hχ hp b e (P i) (A i))
    (Finset.prod_congr rfl fun j _ => dual_part hχ hp b ho (B j) (Q j))) rfl

omit [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ M] [DecidableEq ι] in
/-- Square sums of finitely many lengths with their derivatives. -/
theorem magnitude_sum {a d : ι → M → ℝ} (h : ∀ i, Magnitude g (a i) (d i)) :
    Magnitude g (fun p => √(∑ i, a i p ^ 2))
      (fun p => √(∑ i, d i p ^ 2)) := by
  have hs (p : M) : √(∑ i, a i p ^ 2) ^ 2 = ∑ i, a i p ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have he : (fun p => √(∑ i, a i p ^ 2) ^ 2) = fun p => ∑ i, a i p ^ 2 := funext hs
  refine ⟨fun p => Real.sqrt_nonneg _,?_,fun p v => ?_⟩
  · rw [he]
    exact contMDiff_finsetSum fun i _ => (h i).smooth
  · rw [he]
    have hdiff (i : ι) : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => a i q ^ 2) p :=
      (h i).smooth.mdifferentiable (by simp) p
    have h₁ : mvfderiv I (fun q => ∑ i, a i q ^ 2) p v =
        ∑ i, mvfderiv I (fun q => a i q ^ 2) p v := by
      have key (S : Finset ι) : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => ∑ i ∈ S, a i q ^ 2) p ∧
          mvfderiv I (fun q => ∑ i ∈ S, a i q ^ 2) p v =
            ∑ i ∈ S, mvfderiv I (fun q => a i q ^ 2) p v := by
        classical
        induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact ⟨mdifferentiableAt_const,by rw [mvfderiv_const]; rfl⟩
        | insert i S hi ih =>
          simp only [Finset.sum_insert hi]
          refine ⟨(hdiff i).add ih.1,?_⟩
          rw [mvfderiv_fun_add (hdiff i) ih.1,← ih.2]
          rfl
      exact (key Finset.univ).2
    rw [h₁]
    calc |∑ i, mvfderiv I (fun q => a i q ^ 2) p v|
        ≤ ∑ i, 2 * √(g p v v) * a i p * d i p :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (h i).bound p v)
      _ = 2 * √(g p v v) * ∑ i, a i p * d i p := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 2 * √(g p v v) * (√(∑ i, a i p ^ 2) * √(∑ i, d i p ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
      _ = _ := by ring

end Curvature.Optical.Section.Critical
