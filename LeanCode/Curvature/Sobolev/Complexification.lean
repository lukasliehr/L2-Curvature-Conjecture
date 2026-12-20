import Curvature.Sobolev.Fourier

/-!
# Real finite-dimensional targets in the complex Fourier transform

A fixed orthonormal basis identifies the complexification with an actual
complex Euclidean space. The real and imaginary projections, scalar action
and inner product satisfy the formulas of `st:fourier:conventions`.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Curvature.Sobolev

/-- Complex coordinates in the chosen real orthonormal basis. -/
abbrev Complexified (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  EuclideanSpace ℂ (Fin (Module.finrank ℝ E))

namespace Complexified
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The isometric inclusion `u ↦ u + i0`. -/
def embed : E →ₗᵢ[ℝ] Complexified E where
  toFun u := WithLp.toLp 2 fun j ↦ Complex.ofReal ((stdOrthonormalBasis ℝ E).repr u j)
  map_add' u v := by
    ext j
    simp
  map_smul' c u := by
    ext j
    simp [Complex.real_smul]
  norm_map' u := by
    rw [← (stdOrthonormalBasis ℝ E).repr.norm_map u, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp

@[simp] theorem embed_apply (u : E) (j : Fin (Module.finrank ℝ E)) :
    embed u j = ((stdOrthonormalBasis ℝ E).repr u j : ℂ) := rfl

/-- Real projection, as a continuous real-linear operator. -/
def realPart (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Complexified E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (stdOrthonormalBasis ℝ E).repr.symm (WithLp.toLp 2 fun j ↦ (z j).re)
      map_add' := by
        intro z w
        rw [← map_add]
        congr 1
      map_smul' := by
        intro c z
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext
        simp }

@[simp] theorem repr_realPart (z : Complexified E) (j : Fin (Module.finrank ℝ E)) :
    (stdOrthonormalBasis ℝ E).repr (realPart E z) j = (z j).re := by
  let a : Domain (Module.finrank ℝ E) := WithLp.toLp 2 fun i ↦ (z i).re
  change (stdOrthonormalBasis ℝ E).repr ((stdOrthonormalBasis ℝ E).repr.symm a) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]

def ofPair (u v : E) : Complexified E := embed u + Complex.I • embed v

@[simp] theorem realPart_ofPair (u v : E) : realPart E (ofPair u v) = u := by
  apply (stdOrthonormalBasis ℝ E).repr.injective
  ext j
  simp [ofPair]

@[simp] theorem realPart_embed (u : E) : realPart E (embed u) = u := by
  simpa [ofPair] using realPart_ofPair u (0 : E)

theorem I_smul_ofPair (u v : E) : Complex.I • ofPair u v = ofPair (-v) u := by
  rw [ofPair, ofPair, smul_add, ← mul_smul, Complex.I_mul_I, neg_one_smul, map_neg, add_comm]

/-- Every complex vector is uniquely a sum of the two indicated real vectors. -/
theorem ofPair_decomposition (z : Complexified E) :
    ofPair (realPart E z) (realPart E (-Complex.I • z)) = z := by
  ext j
  simp [ofPair]
  rw [mul_comm Complex.I, Complex.re_add_im]

theorem ofPair_injective {u v u' v' : E} (h : ofPair u v = ofPair u' v') :
    u = u' ∧ v = v' := by
  constructor
  · simpa only [realPart_ofPair] using congrArg (realPart E) h
  · have he := congrArg (fun z ↦ realPart E (Complex.I • z)) h
    simpa [I_smul_ofPair] using he

theorem inner_embed (u v : E) :
    inner ℂ (embed u) (embed v) = Complex.ofReal (inner ℝ u v) := by
  rw [← (stdOrthonormalBasis ℝ E).repr.inner_map_map u v, PiLp.inner_apply,
    PiLp.inner_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [RCLike.inner_apply]

/-- The imaginary cross terms use the first-slot-linear convention. -/
theorem pairing_ofPair (u v u' v' : E) :
    pairing ℂ (ofPair u v) (ofPair u' v') =
      Complex.ofReal (pairing ℝ u u' + pairing ℝ v v') +
      Complex.I * Complex.ofReal (pairing ℝ v u' - pairing ℝ u v') := by
  simp only [pairing, ofPair, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_I, inner_embed, Complex.ofReal_add, Complex.ofReal_sub]
  linear_combination -(Complex.ofReal (inner ℝ v' v)) * Complex.I_sq

theorem norm_ofPair_sq (u v : E) : ‖ofPair u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have he := congrArg Complex.re (pairing_ofPair u v u v)
  simpa [pairing, inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq, ← Complex.ofReal_pow] using he

theorem norm_realPart_le (z : Complexified E) : ‖realPart E z‖ ≤ ‖z‖ := by
  have he := norm_ofPair_sq (realPart E z) (realPart E (-Complex.I • z))
  rw [ofPair_decomposition] at he
  nlinarith [norm_nonneg z, sq_nonneg ‖realPart E (-Complex.I • z)‖]

/-- The same real inclusion is legitimate at every Lebesgue exponent. -/
theorem memLp_embed_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ENNReal} {f : X → E} :
    MemLp (fun x ↦ embed (f x)) p μ ↔ MemLp f p μ := by
  constructor
  · intro hm
    have hc := (realPart E).continuous.comp_aestronglyMeasurable hm.1
    have hc' : AEStronglyMeasurable f μ := by simpa [Function.comp_def] using hc
    exact hm.mono hc' (Filter.Eventually.of_forall fun x ↦ by simp)
  · intro hm
    exact hm.mono (embed.continuous.comp_aestronglyMeasurable hm.1)
      (Filter.Eventually.of_forall fun x ↦ by simp)

end Complexified
end Curvature.Sobolev
