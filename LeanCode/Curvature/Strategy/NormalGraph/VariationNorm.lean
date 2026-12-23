import Curvature.DivCurl.Notation.Geometry
import Curvature.Geometry.CurvatureVariation
import Curvature.Hilbert.Commuted.Norm
import Curvature.Optical.Lapse.Bounds.Lengths

/-!
# The length of the variation of the connection

For `st:fd039-1:connection-speed`, compute in an orthonormal frame. Raising
the first slot keeps the array, so the three permuted copies of `D h` give
the factor `3/2`. The derivative of a scaled two-tensor satisfies the
Leibniz bound with the length of the differential.
-/

open Manifold Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open DivCurl Geometry.CurvatureVariation Tensor
open Harmonic (X)

local notation "S₃" => 𝓘(ℝ,X)

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S₃ ∞ M]
    [Fintype ι] [DecidableEq ι] {g k : BilinearField S₃ M} (hg : IsRiemannian S₃ g)
    {b : Basis ι ℝ X} {x : M} {f : M → ℝ}

local instance (p : M) : FiniteDimensional ℝ (TangentSpace S₃ p) := tangent_finite S₃ p

/-- The entries of a tensor with three lower slots in an orthonormal frame. -/
theorem norm_three (e : Frame hg x) (T : Tensor (TangentSpace S₃ x) 0 3) : hg.tensorNorm T =
    arrayNorm fun q : Spatial × Spatial × Spatial => tensorThree e.val T q.1 q.2.1 q.2.2 := by
  refine (tensorNorm_three (L := hg.flat x) (fun i j => e.property i j) T).trans ?_
  rw [threeNorm,arrayNorm]
  simp only [Fintype.sum_prod_type]

theorem norm_two (e : Frame hg x) (T : Tensor (TangentSpace S₃ x) 0 2) : hg.tensorNorm T =
    arrayNorm fun q : Spatial × Spatial => tensorBlock e.val T q.1 q.2 := by
  refine (tensorNorm_block (L := hg.flat x) (fun i j => e.property i j) T).trans ?_
  rw [blockNorm,arrayNorm]
  simp only [Fintype.sum_prod_type]

theorem norm_differential (e : Frame hg x) (f : M → ℝ) : hg.differentialNorm f x =
    arrayNorm fun i : Spatial => mvfderiv S₃ f x (e.val i) := by
  refine (sq_eq_sq₀ (hg.differentialNorm_nonneg f x) (arrayNorm_nonneg _)).mp ?_
  rw [differentialNorm_sq hg f e,arrayNorm_sq]
  rfl

/-- The variation tensor in an orthonormal frame. -/
theorem variation_entry (e : Frame hg x) (a i j : Spatial) :
    let D := tensorThree e.val (covariantDerivative b hg.toSmoothMetric (ofFormField k) x)
    components e.val 1 2 (variationTensor b hg.toSmoothMetric k x) (![a],![i,j]) =
      (1/2 : ℝ) * (D i a j + D j a i - D a i j) := by
  have h := raise_components e.val (hg.flat x) (hg.symm x) (0 : Fin 1) (0 : Fin 3)
    (lowerVariation b hg.toSmoothMetric k x) Fin.elim0 ![i,j] a
  have e₁ : Fin.insertNth (α := fun _ => Spatial) (0 : Fin 1) a Fin.elim0 = ![a] := by
    funext l; fin_cases l; rfl
  have e₂ (c : Spatial) :
      Fin.insertNth (α := fun _ => Spatial) (0 : Fin 3) c ![i,j] = ![c,i,j] := by
    funext l; fin_cases l <;> rfl
  have he : Matrix.of (fun i j => hg.flat x (e.val i) (e.val j)) = 1 := by
    ext i j
    rw [Matrix.of_apply,Matrix.one_apply]
    exact e.property _ _
  rw [he,inv_one,e₁] at h
  simp only [e₂,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    if_true] at h
  exact h.trans (permuted e.val _ a i j)

/-- The three permuted copies of the derivative. -/
theorem variation_norm : hg.tensorNorm (variationTensor b hg.toSmoothMetric k x) ≤
    3/2 * hg.tensorNorm (covariantDerivative b hg.toSmoothMetric (ofFormField k) x) := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) x
  let D := tensorThree e.val (covariantDerivative b hg.toSmoothMetric (ofFormField k) x)
  let A (q : Spatial × Spatial × Spatial) : ℝ := D q.1 q.2.1 q.2.2
  let φ : (Fin 1 → Spatial) × (Fin 2 → Spatial) ≃ Spatial × Spatial × Spatial :=
    ⟨fun z => (z.1 0,z.2 0,z.2 1),fun q => (![q.1],![q.2.1,q.2.2]),
      fun z => Prod.ext (funext fun l => by fin_cases l; rfl)
        (funext fun l => by fin_cases l <;> rfl),fun _ => rfl⟩
  let s : Spatial × Spatial × Spatial ≃ Spatial × Spatial × Spatial :=
    ⟨fun q => (q.2.1,q.1,q.2.2),fun q => (q.2.1,q.1,q.2.2),fun _ => rfl,fun _ => rfl⟩
  let c : Spatial × Spatial × Spatial ≃ Spatial × Spatial × Spatial :=
    ⟨fun q => (q.2.2,q.1,q.2.1),fun q => (q.2.1,q.2.2,q.1),fun _ => rfl,fun _ => rfl⟩
  have h₁ : hg.tensorNorm (variationTensor b hg.toSmoothMetric k x) =
      arrayNorm (fun q => (1/2 : ℝ) * (A (s q) + A (c q) - A q)) := by
    refine (tensorNorm_eq_arrayNorm (L := hg.flat x) (fun i j => e.property i j) _).trans ?_
    rw [← arrayNorm_reindex φ]
    refine congrArg arrayNorm (funext fun z => ?_)
    refine Eq.trans ?_ (variation_entry hg e (z.1 0) (z.2 0) (z.2 1))
    exact congrArg _ (φ.symm_apply_apply z).symm
  rw [h₁,Optical.Lapse.arrayNorm_smul,abs_of_nonneg (by norm_num),norm_three hg e]
  have h₂ := Optical.Lapse.arrayNorm_two (fun q => A (s q) + A (c q)) A
  have h₃ := arrayNorm_add (A ∘ s) (A ∘ c)
  rw [arrayNorm_reindex,arrayNorm_reindex] at h₃
  change _ ≤ 3/2 * arrayNorm A
  change arrayNorm (fun q => A (s q) + A (c q)) ≤ _ at h₃
  linarith only [h₂,h₃]

/-- The Leibniz bound for a two-tensor with a scalar factor. -/
theorem scaled_derivative {F : Tensor.Field X M 0 2} (hF : RegularOn b ∞ F univ)
    (hf : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f) :
    hg.tensorNorm (covariantDerivative b hg.toSmoothMetric (f • F) x) ≤
      hg.differentialNorm f x * hg.tensorNorm (F x) +
        |f x| * hg.tensorNorm (covariantDerivative b hg.toSmoothMetric F x) := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) x
  have he (G : Tensor.Field X M 0 2) (l i j : Spatial) :
      tensorThree e.val (covariantDerivative b hg.toSmoothMetric G x) l i j =
        tensorBlock e.val (covAt b hg.toSmoothMetric G x (e.val l)) i j := by
    have h := insert_basis e.val (covariantDerivative b hg.toSmoothMetric G x) l Fin.elim0 ![i,j]
    rw [covariantDerivative_insert] at h
    exact h.symm
  have hd (l i j : Spatial) :
      tensorThree e.val (covariantDerivative b hg.toSmoothMetric (f • F) x) l i j =
        mvfderiv S₃ f x (e.val l) * tensorBlock e.val (F x) i j +
        f x * tensorThree e.val (covariantDerivative b hg.toSmoothMetric F x) l i j := by
    let Y : TangentField X M := fun _ => e.val l
    have h := covAlong_leibniz hg.toSmoothMetric Y isOpen_univ (mem_univ x) hF hf.contMDiffOn
    rw [he,he]
    simp only [covAlong,Y,Curvature.act] at h
    rw [h]
    simp only [tensorBlock,Matrix.of_apply,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [norm_three hg e,norm_three hg e,norm_two hg e,norm_differential hg e,← arrayNorm_product,
    ← Optical.Lapse.arrayNorm_smul]
  refine le_trans (le_of_eq (congrArg arrayNorm (funext fun q => ?_))) (arrayNorm_add _ _)
  exact hd q.1 q.2.1 q.2.2

end Curvature.Strategy.NormalGraph
