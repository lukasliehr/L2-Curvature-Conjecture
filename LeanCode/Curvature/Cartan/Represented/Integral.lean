import Curvature.Cartan.Represented.Local
import Curvature.Cartan.Represented.Coarea

/-!
# Bochner integrability and independence of joint profiles

Part 18, Definition 122.11 (`st:cartan-wave:represented`), steps 3–4.
The section map uses the zero class on nonsquare-integrable sections.
Cut coarea transfers null sets of levels to null sets of spacetime.
-/

open Filter MeasureTheory Set Module TopologicalSpace IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Cartan
open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "b₃" => (EuclideanSpace.basisFun (Fin 3) ℝ)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M]
    {h : ReferenceSlab C J a b Φ} {C₀ : ℝ} {ν : Measure Γ} (P : PhaseFamily h C₀ ν)
    [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)

namespace PhaseFamily
open Fourier.ProductL2

variable {c : Coefficients ν} (i : Fin 4) (Q : Plancherel.Joint c)
    {D : Set M}

omit [T2Space M] in
theorem pullback {γ : Γ} {w : Sphere} {q r : ℝ → ℂ}
    (hq : Measurable q) (hr : Measurable r) (he : q =ᵐ[volume] r) :
    P.atom γ w i q =ᵐ[h.spacetime e] P.atom γ w i r := by
  let A := {p : M | q (P.phase γ w p) ≠ r (P.phase γ w p)}
  have hm : Measurable (P.phase γ w) :=
    P.measurable_u.comp (measurable_prodMk_left (x := (γ,w)))
  have ha : MeasurableSet A := (measurableSet_eq_fun (hq.comp hm) (hr.comp hm)).compl
  have hn : (h.spacetime e).restrict (t ⁻¹' P.cut γ) A = 0 := by
    rw [← lintegral_indicator_one ha]
    refine (P.cut_coarea γ w e ((measurable_const (a := (1:ℝ≥0∞))).indicator ha)).2.trans ?_
    refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
    filter_upwards [he] with v hv
    refine Eq.trans (lintegral_congr (fun z => ?_)) lintegral_zero
    have hc : z.val ∈ t ⁻¹' P.cut γ := z.property.1
    have hz : P.phase γ w z.val = v := (indicator_of_mem hc _).trans z.property.2
    have hnot : z.val ∉ A := fun hne => hne (by rw [hz,hv])
    rw [indicator_of_notMem hnot,zero_mul]
  have ht := (ae_restrict_iff' ((P.cut_ord γ).measurableSet.preimage
    h.product.clock_smooth.continuous.measurable)).mp (measure_eq_zero_iff_ae_notMem.mp hn)
  filter_upwards [ht] with p hp
  by_cases hg : t p ∈ P.cut γ
  · have H : q (P.phase γ w p) = r (P.phase γ w p) := not_ne_iff.mp (hp hg)
    rw [atom,atom,H]
  · have hd : t p ∉ interior (P.cut γ) := fun h => hg (interior_subset h)
    rw [P.atom_zero _ _ _ _ hd, P.atom_zero _ _ _ _ hd]

def classes (D : Set M) : Γ × Sphere → Lp ℂ 2 ((h.spacetime e).restrict D) :=
  slice ((h.spacetime e).restrict D) (Function.uncurry (P.field i Q))

omit [T2Space M] in
theorem measurable_classes (D : Set M) : StronglyMeasurable (P.classes e i Q D) := by
  letI : SigmaFinite (h.spacetime e) := (h.sigma_finite e).1
  letI := (Fourier.separable_square_classes ((h.spacetime e).restrict D) ℝ).1
  exact measurable_slice (P.field_measurable i Q)

theorem ae_field (hD : IsCompact D) :
    ∀ᵐ z ∂ν.prod σ, MemLp (P.field i Q z) 2 ((h.spacetime e).restrict D) ∧
      ⇑(P.classes e i Q D z) =ᵐ[(h.spacetime e).restrict D] P.field i Q z := by
  filter_upwards [Q.mem_fibre] with z hz
  have hm : MemLp (P.field i Q z) 2 ((h.spacetime e).restrict D) :=
    ⟨(P.atom_measurable z.1 z.2 i (Q.measurable_fibre z)).aestronglyMeasurable,
      (P.atom_bound e hD z.1 z.2 i (Q.measurable_fibre z)).trans_lt
        (ENNReal.mul_lt_top (factor_finite hD) hz.2)⟩
  exact ⟨hm,coe_slice (f := Function.uncurry (P.field i Q)) (x := z) hm⟩

theorem classes_congr (hD : IsCompact D) (Q' : Plancherel.Joint c) :
    P.classes e i Q D =ᵐ[ν.prod σ] P.classes e i Q' D := by
  filter_upwards [P.ae_field e i Q hD, P.ae_field e i Q' hD, Q.fibre_ae Q'] with z hz hz' he
  have hh : P.field i Q z =ᵐ[h.spacetime e] P.field i Q' z :=
    P.pullback e i (γ := z.1) (w := z.2) (Q.measurable_fibre z) (Q'.measurable_fibre z) he
  exact Lp.ext ((hz.2.trans (ae_restrict_of_ae hh)).trans hz'.2.symm)

theorem integral_bound (hD : IsCompact D) :
    (∫⁻ z, ‖P.classes e i Q D z‖ₑ ∂ν.prod σ) ≤
      factor (h := h) (C₀ := C₀) D * (ENNReal.ofReal (2 * √2 * π) * c.budget) := by
  refine le_trans ?_ (mul_le_mul_right Q.integral_size _)
  rw [← lintegral_const_mul _ Q.measurable_size]
  refine lintegral_mono_ae ?_
  filter_upwards [P.ae_field e i Q hD] with z hz
  rw [Lp.enorm_def,eLpNorm_congr_ae hz.2]
  exact P.atom_bound e hD z.1 z.2 i (Q.measurable_fibre z)

theorem integrable (hD : IsCompact D) : Integrable (P.classes e i Q D) (ν.prod σ) :=
  ⟨(P.measurable_classes e i Q D).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ((P.integral_bound e i Q hD).trans_lt
      (ENNReal.mul_lt_top (factor_finite hD) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top c.finite)))⟩

theorem iterated (hD : IsCompact D) :
    (∀ᵐ γ ∂ν, Integrable (fun w => P.classes e i Q D (γ,w)) σ) ∧
    Integrable (fun γ => ∫ w, P.classes e i Q D (γ,w) ∂σ) ν ∧
    (∫ γ, ∫ w, P.classes e i Q D (γ,w) ∂σ ∂ν) = ∫ z, P.classes e i Q D z ∂ν.prod σ := by
  letI := P.sigma
  exact MaskBackground.bochner (P.integrable e i Q hD)

theorem integral_congr (hD : IsCompact D) (Q' : Plancherel.Joint c) :
    (∫ γ, ∫ w, P.classes e i Q D (γ,w) ∂σ ∂ν) =
      ∫ γ, ∫ w, P.classes e i Q' D (γ,w) ∂σ ∂ν := by
  rw [(P.iterated e i Q hD).2.2,(P.iterated e i Q' hD).2.2]
  exact integral_congr_ae (P.classes_congr e i Q hD Q')

end PhaseFamily
end Curvature.Cartan
