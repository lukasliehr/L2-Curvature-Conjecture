import Curvature.Connection.Cartan

/-!
# Lapse Hessian in the adapted frame

Lemma 37.28 (`st:connection:k-evolution`). The first slot of
the Hessian is the differentiating direction. On each attained
level the rotation block corrects the derivative of the second
frame vector. This description uses full leaf derivatives at a face.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

def spatialHessian (f : M → ℝ) (i j : Fin 3) (p : M) :=
  C.d (fun q => C.d f q j) p i - ∑ l, C.r i p l j * C.d f p l

def nablaA (i j : Fin 3) (p : M) :=
  C.d (C.a j) p i - ∑ l, C.r i p l j * C.a l p

theorem d_lapse (i : Fin 3) (p : M) :
    C.d (lapse I g t) p i = lapse I g t p * C.a i p := by
  have hp := lapse_pos (C.timelike p)
  rw [C.acceleration_log]
  simp only [d,D,C.lapse_smooth.log_deriv p hp,mul_inv_cancel_left₀ hp.ne']

theorem lapse_hessian (i j : Fin 3) (p : M) :
    C.spatialHessian (lapse I g t) i j p =
      lapse I g t p * (C.nablaA i j p + C.a i p * C.a j p) := by
  have he : (fun q => C.d (lapse I g t) q j) = fun q => lapse I g t q * C.a j q :=
    funext (C.d_lapse j)
  have hd : C.d (fun q => lapse I g t q * C.a j q) p i =
      lapse I g t p * C.d (C.a j) p i + C.a j p * C.d (lapse I g t) p i := by
    rw [d,D,mvfderiv_fun_mul (C.lapse_smooth.mdifferentiable p)
      ((C.smooth_a j).mdifferentiable p),add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    rfl
  rw [spatialHessian,he,hd,nablaA]
  simp only [C.d_lapse,mul_left_comm _ (lapse I g t p),← Finset.mul_sum]
  ring

section Level

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {e : N → M}
    (L : Level I J t s e) {f : M → ℝ}

include L in
theorem leaf_directional (hf : SmoothScalar I f) (i : Fin 3) (p : N) :
    D J (C.leafE J e i) (f ∘ e) p = C.d f (e p) i := by
  have h := mfderiv_comp_apply p (hf.mdifferentiable (e p))
    (L.smooth.mdifferentiable (by simp) p) (C.leafE J e i p)
  rw [C.push_leafE L] at h
  exact h

theorem spatialHessian_eq (hf : SmoothScalar I f) (i j : Fin 3) (p : N) :
    C.spatialHessian f i j (e p) =
      hessian (C.spatial L).toSmoothMetric (f ∘ e) p (C.leafE J e i p) (C.leafE J e j p) := by
  have h₁ : D J (C.leafE J e j) (f ∘ e) = (fun q => C.d f q j) ∘ e :=
    funext (C.leaf_directional L hf j)
  have h₂ := C.leaf_directional L (f := fun q => C.d f q j)
    (hf.directional (C.smooth j.succ)) i p
  have h₃ (l : Fin 3) : mvfderiv J (f ∘ e) p (C.leafE J e l p) = C.d f (e p) l :=
    C.leaf_directional L hf l p
  rw [hessian_apply _ (hf.comp L.extension) (C.smooth_leafE L j),h₁,
    C.leafDerivative_frame L,map_sum]
  simp only [map_smul,smul_eq_mul,h₃]
  exact congrArg (· - ∑ l, C.r i (e p) l j * C.d f (e p) l) h₂.symm

/-- In the lifted frame the tangent acceleration is the gradient of
the logarithmic lapse, as identified by `acceleration_gradient`. -/
theorem nablaA_eq (i j : Fin 3) (p : N) :
    C.nablaA i j (e p) =
      inducedField J I e g p ((C.spatial L).vectorDerivative
        (gradient J (inducedField J I e g) (fun q => Real.log (lapse I g t (e q))))
        p (C.leafE J e i p)) (C.leafE J e j p) := by
  have hf := C.lapse_smooth.log (fun q => lapse_pos (C.timelike q))
  have he (k : Fin 3) : C.a k = fun q => C.d (fun z => Real.log (lapse I g t z)) q k :=
    funext (C.acceleration_log k)
  simp only [nablaA,he]
  exact C.spatialHessian_eq L hf i j p

theorem leaf_lapse_hessian (i j : Fin 3) (p : N) :
    hessian (C.spatial L).toSmoothMetric (lapse I g t ∘ e) p
      (C.leafE J e i p) (C.leafE J e j p) =
      lapse I g t (e p) * (C.nablaA i j (e p) + C.a i (e p) * C.a j (e p)) :=
  (C.spatialHessian_eq L C.lapse_smooth i j p).symm.trans (C.lapse_hessian i j (e p))

end Level

theorem spatialHessian_symm {f : M → ℝ} (hf : SmoothScalar I f) (i j : Fin 3) (p : M) :
    C.spatialHessian f i j p = C.spatialHessian f j i p := by
  obtain ⟨K,hK,J,hJ,hM,L⟩ := C.levels (t p) (mem_range_self p)
  let x : Fibre t (t p) := ⟨p,rfl⟩
  exact (C.spatialHessian_eq L hf i j x).trans
    ((hessian_symm _ (hf.comp L.extension) x _ _).trans (C.spatialHessian_eq L hf j i x).symm)

end Curvature.Connection.Setting
