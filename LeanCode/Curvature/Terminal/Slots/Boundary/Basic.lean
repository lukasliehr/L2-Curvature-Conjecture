import Curvature.DivCurl.Recovery.Insertion.Algebra

/-!
# An embedded spacelike hypersurface with a chosen unit normal

For init:slots the normal can have either sign and need not extend
globally. The second form has arbitrary trace. The tensor fields
and basis conventions are the same as for maximal vacuum data.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Slots
open Harmonic (X)
open DivCurl
open DivCurl.MaximalVacuum (position normalCoord patch normalD position_apply
  normalCoord_apply mem_patch correction)
open Chart Atlas Hypersurface
open Tensor.WeightedContractions

local notation "I" => 𝓘(ℝ,X)
variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M] [ChartedSpace K N]
    [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]

structure Plaque (g : BilinearField J N) (j : M → N)
    (T : ∀ p : M, TangentSpace J (j p)) : Prop where
  spatial_dim : finrank ℝ X = 3
  ambient_dim : finrank ℝ F = 4
  atlas : HasChartExtensions J J (id : N → N)
  ambient : IsLorentzian J g
  embedding : Topology.IsEmbedding j
  smooth : ContMDiff I J ∞ j
  positive : ∀ p v, v ≠ 0 → 0 < inducedField I J j g p v v
  normal_smooth : ∀ a : N, ContMDiffOn I 𝓘(ℝ,F) ∞
    (fun p => chartD J a (j p) (T p)) (j ⁻¹' (extChartAt J a).source)
  unit : ∀ p, g (j p) (T p) (T p) = -1
  normal : ∀ p u, g (j p) (T p) (mfderiv I J j p u) = 0

namespace Plaque

variable {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    (h : Plaque g j T) {p q : M}

omit [IsManifold I ∞ M] in
theorem ofMaximal {o : TimeOrientation J g} (m : MaximalVacuum (E := X) g j T o) :
    Plaque g j T :=
  ⟨m.spatial_dim,m.ambient_dim,m.atlas,m.ambient,m.embedding,m.smooth,m.positive,
    m.normal_smooth,m.unit,m.normal⟩

def k : BilinearField I M := Hypersurface.secondForm I J h.ambient.toSmoothMetric j T

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
theorem k_apply (p : M) (u v : TangentSpace I p) :
    h.k p u v = -g (j p) (Hypersurface.derivativeAlong I J h.ambient.toSmoothMetric j T p u)
      (mfderiv I J j p v) :=
  Hypersurface.secondForm_apply I J h.ambient.toSmoothMetric j T p u v

include h in
theorem spatial : IsRiemannian I (inducedField I J j g) := by
  refine ⟨smooth_inducedField h.ambient.toSmoothMetric (h.smooth.mdifferentiable (by simp))
    (chartExtensions_of_smooth h.smooth) ?_, h.positive⟩
  intro p v w he
  by_contra hvw
  have hp := h.positive p (v - w) (sub_ne_zero.mpr hvw)
  rw [map_sub (inducedField I J j g p), he, sub_self, zero_apply] at hp
  exact lt_irrefl _ hp

include h in
omit [IsManifold 𝓘(ℝ, X) ∞ M] in
omit [IsManifold J ∞ N] in
theorem immersion (p : M) : Function.Injective (mfderiv I J j p) := by
  intro u v he
  by_contra huv
  have hp := h.positive p (u - v) (sub_ne_zero.mpr huv)
  rw [inducedField_apply, map_sub, he, sub_self, map_zero] at hp
  exact lt_irrefl _ hp

def frame (b : Frame h.spatial p) : Slot → TangentSpace J (j p) :=
  Fin.cons (T p) (fun i => mfderiv I J j p (b.val i))

@[simp] theorem frame_zero (b : Frame h.spatial p) : h.frame b 0 = T p := rfl

@[simp] theorem frame_succ (b : Frame h.spatial p) (i : Spatial) :
    h.frame b i.succ = mfderiv I J j p (b.val i) := rfl

theorem frame_gram (b : Frame h.spatial p) (a c : Slot) :
    g (j p) (h.frame b a) (h.frame b c) =
      if a = c then (if a = 0 then -1 else 1) else 0 := by
  induction a using Fin.cases <;> induction c using Fin.cases
  · exact h.unit p
  · rename_i i
    simp [h.normal, Ne.symm (Fin.succ_ne_zero i)]
  · rw [h.ambient.symm]
    simp [h.normal]
  · rename_i i k
    simp only [frame_succ, Fin.succ_inj, Fin.succ_ne_zero, if_false]
    exact b.property i k

theorem frame_independent (b : Frame h.spatial p) : LinearIndependent ℝ (h.frame b) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have hi := congrArg (g (j p) (h.frame b i)) hc
  simp only [map_sum, map_smul, smul_eq_mul, frame_gram, mul_ite, mul_zero,
    Fintype.sum_ite_eq, map_zero] at hi
  split_ifs at hi <;> simpa using hi

def adapted (b : Frame h.spatial p) : Basis Slot ℝ (TangentSpace J (j p)) :=
  basisOfLinearIndependentOfCardEqFinrank (h.frame_independent b)
    ((tangent_finrank (p := j p) («I» := J)).trans h.ambient_dim).symm

theorem adapted_apply (b : Frame h.spatial p) (i : Slot) : h.adapted b i = h.frame b i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

@[simp] theorem adapted_zero (b : Frame h.spatial p) : h.adapted b 0 = T p :=
  h.adapted_apply b 0

@[simp] theorem adapted_succ (b : Frame h.spatial p) (i : Spatial) :
    h.adapted b i.succ = mfderiv I J j p (b.val i) := h.adapted_apply b i.succ

theorem lorentz (b : Frame h.spatial p) :
    Observer.LorentzFrame (g (j p)).toBilinForm (h.adapted b) 0 := by
  intro i k
  rw [ContinuousLinearMap.toBilinForm_apply, adapted_apply, adapted_apply]
  exact h.frame_gram b i k

def W (a : ℕ) (p : M) : Tensor (TangentSpace J (j p)) 0 (4+a) :=
  h.ambient.jetTensor a (j p)

omit [IsManifold I ∞ M] in
theorem W_apply (a : ℕ) (p : M) :
    letI := tangent_finite J (j p)
    Tensor.covariantEquiv _ _ (h.W a p) = (h.ambient.jet a (j p)).toMultilinearMap := by
  letI := tangent_finite J (j p)
  rw [W,SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply]

def U (a : ℕ) (τ : Finset (Fin (4+a))) (p : M) :
    Tensor (TangentSpace I p) 0 (4+a-τ.card) :=
  letI := tangent_finite I p
  letI := tangent_finite J (j p)
  temporal τ (T p) (mfderiv I J j p).toLinearMap (h.W a p)

/-- Raise the second slot using the induced metric. -/
def kSharp (h : Plaque g j T) (p : M) :
    Module.End ℝ (TangentSpace I p) :=
  (h.spatial.flat p).symm.toLinearMap.comp (h.k p).toBilinForm

theorem kSharp_lower (h : Plaque g j T) (p : M)
    (u v : TangentSpace I p) :
    inducedField I J j g p (h.kSharp p u) v = h.k p u v :=
  h.spatial.sharp_apply ((h.k p).toBilinForm u) v

end Plaque
end Curvature.Terminal.Slots
