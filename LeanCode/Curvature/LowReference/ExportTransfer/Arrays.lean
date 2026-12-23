import Curvature.Cartan.MixedNorms
import Curvature.LeafHessian.Frame
import Curvature.LowReference.ExportGeometry.Isometry
import Curvature.LowReference.ExportTransfer.Statement

/-!
# The norms of a unit slab as norms of a framed slab

For `st:fd180-7:cartan`. The norms of the matrix arrays of a unit slab are the slice norms and the
mixed norms of its reference slab, for the arrays with the same entries. A spatial derivative only
changes the order of the indices. The pointwise lengths of the curvature, of the second form and of
the logarithmic lapse gradient are the lengths of their arrays in the adapted frame, and the length
of the remainder Z does not change if its rows are lowered.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

universe u

/-! ### The remainder is smooth -/

namespace Curvature.LowReference.ExportTransfer

open Cartan (Potential)
open Cartan.Remainder (remainderArray)
open Connection (Setting)
open Recovery (SmoothArray)

theorem remainderArray_smooth {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (B : Potential I M) (C : Setting I g t) : SmoothArray I (remainderArray B C) := by
  rintro ⟨⟨a,b⟩,u,v⟩
  have h (a b : Fin 4) : SmoothScalar I fun p => ∑ m, C.A a p u m * C.A b p m v :=
    SmoothScalar.sum _ fun m => (C.smooth_A a u m).mul (C.smooth_A b m v)
  have hz : SmoothScalar I fun p => B.Zmat C a b p u v := by
    simp only [Potential.Zmat,Connection.comm,Matrix.add_apply,Matrix.sub_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    exact ((((B.smooth_errorForm C b u v).directional (C.smooth a)).sub
      ((B.smooth_errorForm C a u v).directional (C.smooth b))).sub
        (SmoothScalar.sum _ fun e => (C.smooth_structureCoeff a b e).mul (C.smooth_A e u v))).add
          ((h a b).sub (h b a))
  exact (SmoothScalar.constant (Connection.sign u)).mul hz

end Curvature.LowReference.ExportTransfer

namespace Curvature.Registration.UnitSlab

open Cartan.Mixed (Size)
open Cartan.Remainder (remainderArray remainder_mixed weakSlice weakSlice_size)
open Connection (Mat)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_reindex)
open Harmonic (X)
open Recovery
open SliceMeasurable (timeMeasure)
open UnitTime (domain)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

attribute [local instance] carrier_nonempty

variable {terminal : Bool} (R : UnitSlab.{u} terminal)

/-- The unit slab with its adapted frame as a framed slab. -/
theorem framedSlab : FramedSlab R.C (domain terminal).toInterval (fun s => R.Slice s) R.j :=
  R.cartan.framed

/-! ### Slices and mixed norms -/

section Norms

variable {ι : Type*} [Fintype ι] (F : ι → R.M → Mat)

theorem length_matrices (p : R.M) : R.arrayLength F p = arrayNorm (matrices F p) := by
  simp only [arrayLength,arrayNorm,Fintype.sum_prod_type]
  rfl

theorem size_slice (s : R.J) (q : ℝ≥0∞) :
    R.arraySize F s q = R.framedSlab.leaves.slice q (matrices F) s :=
  congrArg (fun f : R.Slice s → ℝ => eLpNorm f q (R.μ s))
    (funext fun x => R.length_matrices F x.val)

/-- A mixed norm of a unit slab is a norm in time of the sizes on the leaves. -/
theorem mixed_sizes (hF : Continuous (matrices F)) (q : ℝ≥0∞) (S : Size) :
    R.arrayMixed F q S = eLpNorm (fun s : R.J => S.eval (R.framedSlab.leaves.measure s)
      fun x : R.Slice s => (arrayNorm (matrices F x.val)).toNNReal) q
        (timeMeasure (domain terminal).toInterval) := by
  have hm : Measurable fun p => (arrayNorm (matrices F p)).toNNReal :=
    (measurable_length hF.measurable).real_toNNReal
  have h₁ : R.arrayMixed F q S = eLpNorm (fun s : ℝ => S.eval (R.cartan.slab.slice b₃ s)
      fun p => (arrayNorm (matrices F p)).toNNReal) q (volume.restrict R.J.carrier) := by
    simp only [arrayMixed,length_matrices]
  have hJ : MeasurableSet (domain terminal).carrier := (domain terminal).connected.measurableSet
  rw [h₁,← map_comap_subtype_coe hJ,
    (MeasurableEmbedding.subtype_coe hJ).eLpNorm_map_measure]
  exact congrArg (fun f : R.J → ℝ≥0∞ => eLpNorm f q (timeMeasure (domain terminal).toInterval))
    (funext fun s => R.cartan.slab.intrinsic_size b₃ S hm s)

theorem mixed_slice (hF : Continuous (matrices F)) (q p : ℝ≥0∞) :
    R.arrayMixed F q (.lp p) = R.framedSlab.leaves.mixed q p (matrices F) := by
  rw [R.mixed_sizes F hF]
  refine congrArg (fun f : R.J → ℝ≥0∞ => eLpNorm f q (timeMeasure (domain terminal).toInterval))
    (funext fun s => ?_)
  refine congrArg (fun f : R.Slice s → ℝ => eLpNorm f p (R.framedSlab.leaves.measure s))
    (funext fun x => ?_)
  exact Real.coe_toNNReal _ (arrayNorm_nonneg _)

end Norms

/-! ### Arrays with derivatives -/

section Derivatives

variable {ι : Type*} [Fintype ι] (F : ι → R.M → Mat)

omit [Fintype ι] in
theorem matrices_d (p : R.M) : matrices (R.d F) p =
    grad R.C (matrices F) p ∘ Equiv.prodAssoc (Fin 3) ι (Fin 4 × Fin 4) := rfl

theorem length_d (p : R.M) :
    arrayNorm (matrices (R.d F) p) = arrayNorm (grad R.C (matrices F) p) := by
  rw [matrices_d]
  exact arrayNorm_reindex _ _

omit [Fintype ι] in
theorem matrices_dt : matrices (R.dt F) = time R.C (matrices F) := rfl

/-- The second derivatives in the order of the unit slab are the ordered second derivatives. -/
theorem length_dd (p : R.M) :
    arrayNorm (matrices (R.d (R.d F)) p) = arrayNorm (jet R.C 2 (matrices F) p) := by
  rw [length_d,jet_two]
  have h : grad R.C (matrices (R.d F)) p = grad R.C (grad R.C (matrices F)) p ∘
      (Equiv.refl (Fin 3)).prodCongr (Equiv.prodAssoc (Fin 3) ι (Fin 4 × Fin 4)) := rfl
  rw [h]
  exact arrayNorm_reindex _ _

theorem slice_congr {κ κ' : Type*} [Fintype κ] [Fintype κ'] {U : R.M → κ → ℝ} {V : R.M → κ' → ℝ}
    (h : ∀ p, arrayNorm (U p) = arrayNorm (V p)) (q : ℝ≥0∞) (s : R.J) :
    R.framedSlab.leaves.slice q U s = R.framedSlab.leaves.slice q V s :=
  congrArg (fun f : R.Slice s → ℝ => eLpNorm f q (R.framedSlab.leaves.measure s))
    (funext fun x => h x.val)

end Derivatives

/-! ### The remainder -/

theorem length_Z (p : R.M) :
    arrayNorm (matrices R.Z p) = arrayNorm (remainderArray R.potential R.C p) :=
  (remainder_mixed R.potential R.C p).symm

theorem weak_slice (s : R.J) :
    R.weakRemainder s = weakSlice R.framedSlab.leaves (remainderArray R.potential R.C) s := by
  rw [weakSlice_size]
  refine congrArg (fun f : R.Slice s → NNReal => Cartan.Mixed.Size.weakThree.eval (R.μ s) f)
    (funext fun x => ?_)
  rw [R.length_matrices,R.length_Z]
  rfl

/-! ### The lengths of the geometric fields -/

section Geometry

variable (s : R.J) (x : R.Slice s)

/-- The length of the second form is the length of its frame components. -/
theorem second_length :
    (R.slab.level s).kLength x = arrayNorm (secondField R.C x.val) := by
  let L := R.framedSlab.level s
  letI := tangent_finite S₃ x
  have h := DivCurl.tensorNorm_block (L := (R.C.spatial L).flat x)
    (fun i k => R.C.leafFrame_orthonormal L x i k)
    (Tensor.ofFormField (R.C.leafK S₃ (R.j s)) x)
  refine h.trans ((DivCurl.blockNorm_eq _).trans (congrArg arrayNorm (funext fun a => ?_)))
  refine (DivCurl.tensorBlock_ofBilinear _ _ a.1 a.2).trans ?_
  exact R.C.leafK_entry L x a.1 a.2

/-- The length of a differential on a leaf. -/
theorem differential_length {f : R.Slice s → ℝ} (hf : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f) :
    (R.slab.level s).spatial.tensorNorm ((Tensor.oneFormEquiv _).symm
      (mvfderiv S₃ f x).toLinearMap) =
        Green.covectorLength (R.γ s) (mvfderiv S₃ f) x := by
  rw [LowReference.ExportGeometry.covector_length _ hf]
  exact (congrFun (LeafHessian.length_differential (R.slab.level s).spatial f) x).symm

/-- The length of `∇ log n` is the length of its frame components. -/
theorem log_length :
    (R.slab.level s).logLength x = arrayNorm (accelerationField R.C x.val) := by
  let L := R.framedSlab.level s
  have hs : SmoothScalar A₄ fun p => Real.log (R.n p) :=
    R.C.lapse_smooth.log fun p => lapse_pos (R.C.timelike p)
  have hf : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ fun y : R.Slice s => Real.log (R.n y.val) :=
    (Coarea.scalar_contMDiff hs).comp L.smooth
  refine (R.differential_length s x hf).trans ?_
  refine (length_restrict R.C L hs x).trans ?_
  have h : grad R.C (single fun p => Real.log (R.n p)) x.val =
      accelerationField R.C x.val ∘ Equiv.prodPUnit (Fin 3) :=
    funext fun a => (R.C.acceleration_log a.1 x.val).symm
  change arrayNorm (grad R.C (single fun p => Real.log (R.n p)) x.val) = _
  rw [h]
  exact arrayNorm_reindex _ _

/-- The observer length of the curvature is the length of the array `𝐑`. -/
theorem curvature_length (p : R.M) :
    R.slab.curvatureLength p = arrayNorm (curvatureField R.C p) := by
  have h : Bel.TFrame R.C.orientation (R.C.frame p).orientation (normal A₄ R.g R.τ p)
      (R.C.frame p) := {
    future := ⟨normal_future_oriented R.C.orientation R.C.timelike R.C.past p,
      normal_unit (R.C.timelike p)⟩
    head := R.C.first p
    frame := R.C.orthonormal p
    positive := rfl }
  have h₁ := h.observer_four R.C.metric (R.C.metric.jetTensor 0 p)
  have h₀ : 0 ≤ R.slab.curvatureLength p := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ h₀ (arrayNorm_nonneg _)).mp ?_
  refine Eq.trans h₁ ?_
  rw [DivCurl.arrayNorm_sq]
  simp only [WeylArray.lengthSq,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Cartan.curvature_entry R.C.metric.toSmoothMetric (R.C.frame p) a b c d]
  refine (congrArg (· ^ 2) (R.C.four_eq_F a b c d p)).trans ?_
  change (Connection.sign c * R.C.F a b p c d) ^ 2 = R.C.F a b p c d ^ 2
  rw [mul_pow,sq (Connection.sign c),Connection.sign_mul,one_mul]

end Geometry

theorem size_second (s : R.J) (q : ℝ≥0∞) :
    R.kSize s q = R.framedSlab.leaves.slice q (secondField R.C) s :=
  congrArg (fun f : R.Slice s → ℝ => eLpNorm f q (R.μ s)) (funext fun x => R.second_length s x)

theorem size_log (s : R.J) (q : ℝ≥0∞) :
    R.logSize s q = R.framedSlab.leaves.slice q (accelerationField R.C) s :=
  congrArg (fun f : R.Slice s → ℝ => eLpNorm f q (R.μ s)) (funext fun x => R.log_length s x)

theorem size_curvature (s : R.J) :
    R.curvatureSize s = R.framedSlab.leaves.slice 2 (curvatureField R.C) s :=
  congrArg (fun f : R.Slice s → ℝ => eLpNorm f 2 (R.μ s))
    (funext fun x => R.curvature_length x.val)

end Curvature.Registration.UnitSlab
