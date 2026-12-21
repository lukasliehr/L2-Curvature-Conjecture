import Curvature.Angular.Frequency
import Curvature.Measure.Transport
import Curvature.Fourier.Background.Transforms

/-!
# The positive unnormalized Fourier exponent on the real line

Lemma 109.3 (`st:fm161-1:fourier-scale`). Use the positive instance of
the angular-frequency transform on Borel Lebesgue classes. Reflection
preserves the measure. Conjugation is taken on classes and its identity
is extended from the common integrable domain by density.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal Real SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Atoms

abbrev Line : Type := Lp ℂ 2 (volume : Measure ℝ)

namespace FourierScale
open Angular.Frequency

private def plus : Sign := ⟨1, .inr rfl⟩

private theorem scale (g : Line) : ‖transform plus g‖ = √(2 * π) * ‖g‖ := by
  rw [transform_norm,Module.finrank_self,Nat.cast_one,← Real.sqrt_eq_rpow]

/-- Pull the inverse unitary transform back by division by `2π`. -/
def positive : Line →L[ℂ] Line :=
  (transform (V := ℝ) plus).toLinearMap.mkContinuous (√(2 * π)) fun g => (scale g).le

theorem norm (g : Line) : ‖positive g‖ = √(2 * π) * ‖g‖ := scale g

theorem norm_sq (g : Line) : ‖positive g‖ ^ 2 = 2 * π * ‖g‖ ^ 2 := by
  rw [norm,mul_pow,Real.sq_sqrt (by positivity)]

theorem scaled_inverse (g : Line) {f : ℝ → ℂ} (hf : ⇑(𝓕⁻ g : Line) =ᵐ[volume] f) :
    ⇑(positive g) =ᵐ[volume] fun v => f (v / (2 * π)) := by
  have he : ⇑(unitary plus g) =ᵐ[volume] f := by rw [plus,unitary_pos]; exact hf
  refine (transform_rep plus he).trans (.of_forall fun v => ?_)
  dsimp only
  rw [smul_eq_mul,div_eq_mul_inv,mul_comm]

def kernel (t v : ℝ) : ℂ := Complex.exp (↑(t * v) * Complex.I)
def ordinary (f : ℝ → ℂ) (v : ℝ) := ∫ t, kernel t v * f t

private theorem ordinary_eq (f : ℝ → ℂ) : ordinary f = representative plus f := by
  funext v
  rw [representative_apply]
  simp only [ordinary,kernel,plus,Real.inner_apply,one_mul]

theorem integral_rep {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (∀ v, Integrable (fun t => kernel t v * f t)) ∧ Continuous (ordinary f) ∧
      ⇑(positive (h₂.toLp f)) =ᵐ[volume] ordinary f := by
  rw [ordinary_eq]
  obtain ⟨hi,hc,_⟩ := representative_bound plus hf
  refine ⟨fun v => ?_,hc,integral_plancherel plus hf h₂⟩
  simpa only [kernel,Sobolev.kernel,plus,Real.inner_apply,one_mul,smul_eq_mul] using hi v

theorem star_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    star (hf.toLp f) = hf.star.toLp (star f) := by
  apply Lp.ext
  apply (Lp.coeFn_star _).trans
  refine EventuallyEq.trans ?_ hf.star.coeFn_toLp.symm
  exact hf.coeFn_toLp.mono fun _ hx => congrArg star hx

theorem continuous_conjugate {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Continuous (star : Lp ℂ 2 μ → Lp ℂ 2 μ) := by
  let L := Complex.conjCLE.toContinuousLinearMap
  have he : (star : Lp ℂ 2 μ → Lp ℂ 2 μ) = L.compLpL 2 μ := by
    funext g
    exact Lp.ext ((Lp.coeFn_star g).trans (L.coeFn_compLpL g).symm)
  rw [he]
  exact (L.compLpL 2 μ).continuous

def reflect : Line →ₗᵢ[ℂ] Line :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => -t) Transport.reflection

theorem reflect_rep (g : Line) : ⇑(reflect g) =ᵐ[volume] fun v => g (-v) :=
  Lp.coeFn_compMeasurePreserving g Transport.reflection

theorem ordinary_conjugate (f : ℝ → ℂ) (v : ℝ) :
    ordinary (star f) (-v) = conj (ordinary f v) := by
  rw [ordinary,ordinary,← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  change kernel t (-v) * conj (f t) = _
  rw [map_mul,kernel,kernel,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp

private theorem integrable_conjugate {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    reflect (positive (star (h₂.toLp f))) = star (positive (h₂.toLp f)) := by
  have hi : Integrable (star f) := Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  rw [star_toLp]
  refine Lp.ext ((reflect_rep _).trans ?_)
  have ha := Transport.reflection.quasiMeasurePreserving.ae_eq_comp
    (integral_rep hi h₂.star).2.2
  filter_upwards [ha,(integral_rep hf h₂).2.2,Lp.coeFn_star (positive (h₂.toLp f))] with v hv h h'
  exact hv.trans ((ordinary_conjugate f v).trans ((congrArg conj h.symm).trans h'.symm))

theorem conjugate (g : Line) : reflect (positive (star g)) = star (positive g) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ (E := ℝ) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have he : (fun g : Line => reflect (positive (star g))) = (fun g => star (positive g)) :=
    hd.equalizer (reflect.continuous.comp (positive.continuous.comp (continuous_conjugate volume)))
      ((continuous_conjugate volume).comp positive.continuous)
      (funext fun f => integrable_conjugate f.integrable (f.memLp 2))
  exact congrFun he g

theorem conjugate_ae (g : Line) :
    ∀ᵐ v ∂volume, positive (star g) (-v) = conj (positive g v) := by
  have h := reflect_rep (positive (star g))
  rw [conjugate] at h
  exact h.symm.trans (Lp.coeFn_star _)

end FourierScale
end Curvature.Atoms
