import Curvature.AngularCutoff.Metric.Regularized
import Curvature.Optical.Lapse.Bounds.Norms
import Curvature.Optical.Lapse.Trace.Manifold
import Curvature.Optical.Section.Critical.Leaf
import Curvature.Optical.ShortNull.Trace

/-!
# Lengths of sections and their regularization

Analytic part of Lemma `st:fd145-1:section-length`. A length `a` has the derivative length `d`
when its square is smooth and `|d(a²)(v)| ≤ 2 √g(v,v) a d`, which is what a compatible connection
gives for a section. The regularized length `√(a² + ε²) - ε` is then smooth, lies between zero
and `a`, and its differential is at most `d`. The scalar traces apply to it, and Fatou's lemma
carries their uniform bounds to `a` itself.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Section.Critical
open Heat.Plane (X)
open CoordinateDensity (differentialLength)
open DivCurl.Recovery.Kato (regularize)
open ShortNull (LeafChart)

section Pointwise
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {J : ModelWithCorners ℝ E H}
    {g : BilinearField J N} {a d : N → ℝ} {ε : ℝ}

/-- The length `a` has the derivative length `d` for the metric `g` in the derivative slot. -/
structure Magnitude (g : BilinearField J N) (a d : N → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ a p
  smooth : ContMDiff J 𝓘(ℝ,ℝ) ∞ fun p => a p ^ 2
  bound : ∀ (p : N) (v : TangentSpace J p),
    |mvfderiv J (fun q => a q ^ 2) p v| ≤ 2 * √(g p v v) * a p * d p

namespace Magnitude
variable (h : Magnitude g a d)
include h

/-- The regularized length varies at most as fast as the section in every direction. -/
theorem direction (hε : 0 < ε) (p : N) (v : TangentSpace J p) :
    |mvfderiv J (regularize a ε) p v| ≤ √(g p v v) * |d p| := by
  have hr : 0 < √(a p ^ 2 + ε ^ 2) := by positivity
  have hd := RegularizedLength.derivative h.smooth hε p v
    (d := mvfderiv J (fun q => a q ^ 2) p v / 2) (by ring)
  rw [hd,abs_div,abs_of_pos hr,div_le_iff₀ hr,abs_div,abs_of_pos (two_pos : (0:ℝ) < 2),
    div_le_iff₀ two_pos]
  have ha : a p ≤ √(a p ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  calc
    _ ≤ 2 * √(g p v v) * a p * d p := h.bound p v
    _ ≤ 2 * √(g p v v) * a p * |d p| := mul_le_mul_of_nonneg_left (le_abs_self _)
        (mul_nonneg (by positivity) (h.nonneg p))
    _ = √(g p v v) * |d p| * a p * 2 := by ring
    _ ≤ _ := by gcongr

/-- The covector length of the regularized length is at most the derivative length. -/
theorem regularized [FiniteDimensional ℝ E] [IsManifold J ∞ N] (hg : IsRiemannian J g)
    (hε : 0 < ε) (p : N) : differentialLength g (regularize a ε) p ≤ |d p| := by
  obtain ⟨B,hB⟩ := hg.exists_ortho p
  set c : _ → ℝ := fun i => mvfderiv J (regularize a ε) p (B i)
  set v : TangentSpace J p := ∑ i, c i • B i
  have hs : g p v v = ∑ i, c i ^ 2 := by
    refine (hB.squared v).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [show B.repr v i = c i by simp [v,Finsupp.single_apply]]
  have hv : mvfderiv J (regularize a ε) p v = ∑ i, c i ^ 2 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,sq]
  have hl : differentialLength g (regularize a ε) p = √(∑ i, c i ^ 2) := by
    rw [CoordinateDensity.differentialLength_frame hg hB]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs,sq_abs])
  have hp : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hk := h.direction hε p v
  rw [hv,abs_of_nonneg hp,hs] at hk
  rw [hl]
  rcases (Real.sqrt_nonneg (∑ i, c i ^ 2)).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact abs_nonneg _
  · refine le_of_mul_le_mul_left ?_ h₀
    rwa [Real.mul_self_sqrt hp]

end Magnitude
end Pointwise

section Approximation
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {J : ModelWithCorners ℝ E H}
    {g : BilinearField J N} {a d : N → ℝ}

private theorem scale_pos (n : ℕ) : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity

private theorem regular (h : Magnitude g a d) (n : ℕ) :
    ContMDiff J 𝓘(ℝ,ℝ) 1 (regularize a (1 / ((n:ℝ) + 1))) :=
  (RegularizedLength.smooth h.smooth (scale_pos n)).of_le (by simp)

variable [MeasurableSpace N]

private theorem value_le (h : Magnitude g a d) (n : ℕ) (p : ℝ≥0∞) (μ : Measure N) :
    eLpNorm (regularize a (1 / ((n:ℝ) + 1))) p μ ≤ eLpNorm a p μ := by
  refine eLpNorm_mono fun x => ?_
  have hr := DivCurl.Recovery.Kato.range (scale_pos n) (h.nonneg x)
  rw [Real.norm_of_nonneg hr.1,Real.norm_of_nonneg (h.nonneg x)]
  exact hr.2

private theorem rate_le [FiniteDimensional ℝ E] [IsManifold J ∞ N] (h : Magnitude g a d)
    (hg : IsRiemannian J g) (n : ℕ) (p : ℝ≥0∞) (μ : Measure N) :
    eLpNorm (differentialLength g (regularize a (1 / ((n:ℝ) + 1)))) p μ ≤ eLpNorm d p μ := by
  refine eLpNorm_mono fun x => ?_
  rw [Real.norm_of_nonneg (CoordinateDensity.differentialLength_nonneg _ _ _)]
  exact h.regularized hg (scale_pos n) x

/-- Fatou's lemma for the regularized lengths. -/
private theorem limit_le [BorelSpace N] (h : Magnitude g a d) {p B : ℝ≥0∞} {μ : Measure N}
    (hb : ∀ n : ℕ, eLpNorm (regularize a (1 / ((n:ℝ) + 1))) p μ ≤ B) : eLpNorm a p μ ≤ B := by
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n : ℕ => regularize a (1 / ((n:ℝ) + 1)))
    (fun n => (regular h n).continuous.measurable.aestronglyMeasurable) a
    (.of_forall fun x => DivCurl.Recovery.Kato.limit (h.nonneg x))).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun c hc =>
    (hc.exists.choose_spec).trans (hb _)

end Approximation

section Trace
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [IsManifold J ∞ N]
    {g : BilinearField J N} {w a d : N → ℝ} {D S T : ℝ} (Φ : LeafChart J g w D)
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : Magnitude g a d)
include h

/-- The critical trace of a length, from the `L^{3/2}` norm of the derivative length. -/
theorem magnitude_critical (hS : GradientConstant S)
    (h₂ : eLpNorm a 2 (Φ.riemannian.volumeMeasure b) < ⊤) (v : ℝ) :
    eLpNorm a 2 (Φ.chart v).area ≤ ENNReal.ofReal (√(2*S) * D^2) *
      eLpNorm d (3/2) (Φ.riemannian.volumeMeasure b) :=
  limit_le h fun n => (critical_leaf_le Φ b hS (regular h n)
    ((value_le h n _ _).trans_lt h₂) v).trans (mul_le_mul_right (rate_le h Φ.riemannian n _ _) _)

/-- The trace of a length at the exponents between two and four. The constant contains only the
planar constant and the comparison number. -/
theorem magnitude_range (hT : HalfConstant T) (v : ℝ) {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≤ 4) :
    eLpNorm a p (Φ.chart v).area ≤ ENNReal.ofReal (max 1 T * D^(7/2:ℝ)) *
      (eLpNorm a 2 (Φ.riemannian.volumeMeasure b) +
        eLpNorm d 2 (Φ.riemannian.volumeMeasure b)) := by
  have hD : 1 ≤ D := Φ.one_le
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hT₀ := hT.pos
  set M := eLpNorm a 2 (Φ.riemannian.volumeMeasure b) +
    eLpNorm d 2 (Φ.riemannian.volumeMeasure b)
  have hk : 0 < max 1 T * D^(7/2:ℝ) := by positivity
  rcases eq_top_or_lt_top M with hM | hM
  · rw [hM,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk).ne']
    exact le_top
  have h₁ : (2:ℝ)^(-(1/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
  refine limit_le h fun n => ?_
  set f := regularize a (1 / ((n:ℝ) + 1))
  have hs : Φ.size b f ≤ M := add_le_add (value_le h n _ _) (rate_le h Φ.riemannian n _ _)
  obtain ⟨-,hA,hB,-⟩ := Φ.trace_bounds b (regular h n) v
  have hA' : eLpNorm f 2 (Φ.chart v).area ≤ ENNReal.ofReal (max 1 T * D^(7/2:ℝ)) * M := by
    refine hA.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hs)
    refine mul_le_mul (h₁.trans (le_max_left _ _)) ?_ (by positivity) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  have hh : ShortNull.flatHalf (fun y : X => f (Φ.map (v,y))) < ⊤ :=
    hB.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hs.trans_lt hM))
  have hB' : eLpNorm f 4 (Φ.chart v).area ≤ ENNReal.ofReal (max 1 T * D^(7/2:ℝ)) * M := by
    refine ((Φ.chart v).eLpNorm_comparison f 4).1.trans ?_
    refine (mul_le_mul_right ((hT.bound _ hh).trans (mul_le_mul_right
      (hB.trans (mul_le_mul_right hs _)) _)) _).trans ?_
    rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),ENNReal.toReal_ofNat]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    calc
      _ = (2^(-(1/2:ℝ)) * T) * (D^(4:ℝ)⁻¹ * D^(5/4:ℝ)) := by ring
      _ ≤ (1 * T) * D^(7/2:ℝ) := by
        rw [← Real.rpow_add hD₀]
        gcongr
        norm_num
      _ ≤ _ := by
        rw [one_mul]
        gcongr
        exact le_max_right _ _
  have h₀ : p ≠ 0 := (zero_lt_two.trans_le hp).ne'
  have ht : p ≠ ⊤ := (hp'.trans_lt (by finiteness)).ne
  have hq : 2 ≤ p.toReal := by simpa using (ENNReal.toReal_le_toReal (by norm_num) ht).mpr hp
  have hq' : p.toReal ≤ 4 := by simpa using (ENNReal.toReal_le_toReal ht (by norm_num)).mpr hp'
  have hq₀ : 0 < p.toReal := zero_lt_two.trans_le hq
  let θ := 2 - 4 / p.toReal
  have hθ : θ ∈ Icc (0:ℝ) 1 := by
    constructor
    · have h : 4 / p.toReal ≤ 4 / 2 := div_le_div_of_nonneg_left (by norm_num) two_pos hq
      change 0 ≤ 2 - 4 / p.toReal
      linarith only [h]
    · have h : 4 / 4 ≤ 4 / p.toReal := div_le_div_of_nonneg_left (by norm_num) hq₀ hq'
      change 2 - 4 / p.toReal ≤ 1
      linarith only [h]
  have he : ENNReal.ofReal (1-θ) / 2 + ENNReal.ofReal θ / 4 = p⁻¹ := by
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (ENNReal.inv_ne_top.mpr h₀)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_div,ENNReal.toReal_div,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hθ.2),ENNReal.toReal_ofReal hθ.1,ENNReal.toReal_inv]
    simp only [θ,ENNReal.toReal_ofNat]
    ring
  exact Lapse.eLpNorm_interpolate (regular h n).continuous.measurable hθ he hA' hB'

end Trace
end Curvature.Optical.Section.Critical
