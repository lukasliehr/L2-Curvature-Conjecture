import Curvature.Connection.Cartan

/-!
# External divergence and the temporal connection

Lemmas 37.6 and 37.9 (`st:connection:divergence`,
`st:connection:Q-lemma`). Trace the external one-form index
only. The normal correction in the spatial trace vanishes by
maximality. On each actual leaf the remaining trace agrees with
the divergence of the restriction.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

theorem acceleration_sum (p : M) :
    C.metric.vectorDerivative (C.e 0) p (C.e 0 p) =
      ∑ i : Fin 3, C.a i p • C.e i.succ p := by
  rw [C.derivative_frame,Fin.sum_univ_succ,(C.skew_entries p _).1,zero_smul,zero_add]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· • C.e i.succ p) (C.temporal_boost i p).2.1

theorem spatial_trace (p : M) :
    ∑ i : Fin 3, C.metric.vectorDerivative (C.e i.succ) p (C.e i.succ p) =
      ∑ i : Fin 3, C.spatialDerivative p (C.e i.succ p) i := by
  have he (i : Fin 3) : C.spatialDerivative p (C.e i.succ p) i =
      C.metric.vectorDerivative (C.e i.succ) p (C.e i.succ p) + C.k i i p • C.e 0 p := by
    have hh := (C.boost_entries p i i).2.2.2.2.2.2.1
    rw [spatialDerivative,← C.e_zero,hh]
  simp only [he,Finset.sum_add_distrib,← Finset.sum_smul,C.trace_zero,zero_smul,add_zero]

def spatialDiv (η : ∀ p : M, Dual ℝ (TangentSpace I p)) (p : M) :=
  ∑ i : Fin 3, (D I (C.e i.succ) (fun q => η q (C.e i.succ q)) p -
    η p (C.spatialDerivative p (C.e i.succ p) i))

theorem divOne_split (η : ∀ p : M, Dual ℝ (TangentSpace I p))
    (hη : ∀ i, SmoothScalar I (fun q => η q (C.e i q))) (p : M) :
    C.divOne η p =
      -C.T (fun q => η q (C.e 0 q)) p +
        (∑ i : Fin 3, C.a i p * η p (C.e i.succ p)) + C.spatialDiv η p := by
  rw [C.divOne_eq η hη,Fin.sum_univ_succ,sign_zero,neg_one_mul,neg_sub,
    C.acceleration_sum,map_sum,spatialDiv,T]
  simp only [sign_succ,one_mul,map_smul,smul_eq_mul,Finset.sum_sub_distrib]
  rw [← map_sum,C.spatial_trace,map_sum]
  ring

def slot (W : ∀ q : M, TangentSpace I q →ₗ[ℝ] Mat) (u v : Fin 4) (q : M) :
    Dual ℝ (TangentSpace I q) := (Matrix.entryLinearMap ℝ ℝ u v).comp (W q)

def divMatrix (W : ∀ q : M, TangentSpace I q →ₗ[ℝ] Mat) (p : M) : Mat :=
  Matrix.of fun u v => C.divOne (slot W u v) p

def spatialDivMatrix (W : ∀ q : M, TangentSpace I q →ₗ[ℝ] Mat) (p : M) : Mat :=
  Matrix.of fun u v => C.spatialDiv (slot W u v) p

theorem divergence (W : ∀ q : M, TangentSpace I q →ₗ[ℝ] Mat)
    (hW : ∀ i u v, SmoothScalar I (fun q => W q (C.e i q) u v)) (p : M) :
    C.divMatrix W p = -matrix C.T (fun q => W q (C.e 0 q)) p +
      (∑ i : Fin 3, C.a i p • W p (C.e i.succ p)) + C.spatialDivMatrix W p := by
  ext u v
  simp only [divMatrix,spatialDivMatrix,matrix,Matrix.of_apply,Matrix.add_apply,
    Matrix.neg_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact C.divOne_split (slot W u v) (fun i => hW i u v) p

theorem S_spatialDiv (p : M) : C.S p = C.spatialDivMatrix C.Aform p := by
  ext u v
  exact C.S_entry p u v

theorem Q_eq (p : M) : C.Q p = -matrix C.T (C.A 0) p + C.Pi p := by
  rw [Pi,C.S_spatialDiv,← add_assoc]
  exact C.divergence C.Aform C.smooth_A p

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

theorem spatialDiv_leaf (η : ∀ p : M, Dual ℝ (TangentSpace I p))
    (hη : ∀ i, SmoothScalar I (fun q => η q (C.e i q))) (p : N) :
    C.spatialDiv η (j p) = C.restrictDiv L η p := by
  rw [spatialDiv,restrictDiv,leafDiv]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·) ?_ ?_
  · have he : (fun q => restrictOne J j η q (C.leafE J j i q)) =
        (fun q => η q (C.e i.succ q)) ∘ j := by
      funext q
      change η (j q) (mfderiv J I j q (C.leafE J j i q)) = _
      rw [C.push_leafE L]
      rfl
    rw [he]
    have h := mfderiv_comp_apply p ((hη i.succ).mdifferentiable (j p))
      (L.smooth.mdifferentiable (by simp) p) (C.leafE J j i p)
    rw [C.push_leafE L] at h
    exact h.symm
  · change _ = η (j p) (mfderiv J I j p _)
    rw [C.push_leafDerivative L,C.push_leafE L]

theorem divergence_leaf (W : ∀ q : M, TangentSpace I q →ₗ[ℝ] Mat)
    (hW : ∀ i u v, SmoothScalar I (fun q => W q (C.e i q) u v)) (p : N) :
    C.divMatrix W (j p) = -matrix C.T (fun q => W q (C.e 0 q)) (j p) +
      (∑ i : Fin 3, C.a i (j p) • W (j p) (C.e i.succ (j p))) +
      Matrix.of (fun u v => C.restrictDiv L (slot W u v) p) := by
  rw [C.divergence W hW]
  congr 1
  ext u v
  exact C.spatialDiv_leaf L (slot W u v) (fun i => hW i u v) p

end Curvature.Connection.Setting
