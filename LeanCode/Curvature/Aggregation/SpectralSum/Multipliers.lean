import Curvature.Aggregation.SpectralSum.PhysicalOperators
import Curvature.Aggregation.SpectralSum.SliceDivergence

/-!
# The symbols of the shell estimate

For Lemma `st:fd147-1:tensor-annuli`, step 2. For `m = 1` and `m = g_t(N,E_k)` put `q = m a_p`. With
one constant `C`, chosen from the fixed constants alone, each of `q`, `bq`, `ρq` is bounded by
`C e_p` with derivatives along the frame bounded by `C e_p` on the faces, and the own norms of
`div(qN)` and `w = div(bqN)` are at most `C e_p`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.AngularGeometry (two)
open SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- A bound for the supremum over the slab and all angles is a pointwise bound. -/
theorem SignedPrefix.le_of_sup {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {z : ℝ × Space → Sphere → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (h : X.supNorm (fun x θ => ‖z x θ‖ₑ) ≤ ENNReal.ofReal G) {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S)
    (θ : Sphere) : |z x θ| ≤ G := by
  have h1 : ‖z x θ‖ₑ ≤ X.supNorm fun x θ => ‖z x θ‖ₑ :=
    le_iSup₂_of_le (f := fun x (_ : x ∈ Icc (0:ℝ) S ×ˢ (univ : Set Space)) => ⨆ θ, ‖z x θ‖ₑ)
      x ⟨hx,mem_univ _⟩ (le_iSup (fun θ => ‖z x θ‖ₑ) θ)
  rw [Real.enorm_eq_ofReal_abs] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hG).mp (h1.trans h)

namespace PhysicalChoices

variable (C : PhysicalChoices p)

/-- The size of the multipliers. -/
def multConstant : ℝ := 1 + C.tests.phys + 384 * C.K ^ 3

/-- The size of `bq` relative to `e_p`. -/
def lapseConstant : ℝ := 2 * (C.multConstant * C.tests.phys)

/-- The size of `q` relative to `e_p`. -/
def symbolConstant : ℝ := 2 * ((10 + 4 * C.tests.phys) * C.lapseConstant)

/-- A common bound for the symbols of the shell estimate and their derivatives. -/
def shellConstant : ℝ := 1 + C.lapseConstant + C.symbolConstant +
  2 * ((C.K ^ 2 + SignedPrefix.densityConstant C.toPrefixChoices) * C.symbolConstant) +
    3 * (1 + C.tests.phys) * C.lapseConstant + 3 * (1 + C.tests.phys) * C.symbolConstant

theorem constants_nonneg : 0 ≤ C.multConstant ∧ 0 ≤ C.lapseConstant ∧ 0 ≤ C.symbolConstant ∧
    0 ≤ C.K ^ 2 + SignedPrefix.densityConstant C.toPrefixChoices := by
  have h1 := zero_le_one.trans C.tests.one_le_phys
  have h2 := zero_le_one.trans C.one_le_K
  have h3 : 0 ≤ C.multConstant := by
    rw [multConstant]
    positivity
  have h4 : 0 ≤ C.lapseConstant := by
    rw [lapseConstant]
    positivity
  refine ⟨h3,h4,?_,add_nonneg (sq_nonneg _) SignedPrefix.densityConstant_nonneg⟩
  rw [symbolConstant]
  positivity

theorem one_le_shellConstant : 1 ≤ C.shellConstant := by
  obtain ⟨-,h2,h3,h4⟩ := C.constants_nonneg
  have h1 := zero_le_one.trans C.tests.one_le_phys
  have h5 : 0 ≤ C.lapseConstant + C.symbolConstant +
      2 * ((C.K ^ 2 + SignedPrefix.densityConstant C.toPrefixChoices) * C.symbolConstant) +
        3 * (1 + C.tests.phys) * C.lapseConstant + 3 * (1 + C.tests.phys) * C.symbolConstant := by
    positivity
  rw [shellConstant]
  linarith

end PhysicalChoices

namespace PhysicalData

variable {C : PhysicalChoices p} {S η : ℝ} (D : PhysicalData C S η) {x : ℝ × Space}

/-- The multipliers `m = 1` and `m = g_t(N,E_k)`. -/
def mult : Option (Fin 3) → ℝ × Space → Sphere → ℝ
  | none, _, _ => 1
  | some k, x, θ => D.datum.slab.slice x (D.N x θ) (D.frame.E k x)

/-- The symbol `q = m a_p`. -/
def shellSymbol (o : Option (Fin 3)) (m : ℕ) (x : ℝ × Space) (θ : Sphere) : ℝ :=
  D.mult o x θ * D.aSymbol m x θ

theorem mult_smooth : ∀ o, SmoothAmp S (D.mult o)
  | none => .const 1
  | some k => D.component_smooth D.frame k

theorem mult_le (hx : x.1 ∈ Icc 0 S) (θ : Sphere) : ∀ o, |D.mult o x θ| ≤ 1
  | none => abs_one.le
  | some k => D.component_le D.frame hx θ k

theorem shellSymbol_smooth (o : Option (Fin 3)) (m : ℕ) : SmoothAmp S (D.shellSymbol o m) :=
  (D.mult_smooth o).mul (D.aSymbol_smooth m)

/-- `q = (b-1)^p m a_0`. -/
theorem shellSymbol_power (o : Option (Fin 3)) (m : ℕ) (x : ℝ × Space) (θ : Sphere) :
    D.shellSymbol o m x θ = (D.b x θ - 1) ^ m * D.shellSymbol o 0 x θ := by
  change D.mult o x θ * (C.χ₀ x.2 * D.wave x θ * (D.b x θ - 1) ^ m) =
    (D.b x θ - 1) ^ m * (D.mult o x θ * (C.χ₀ x.2 * D.wave x θ * (D.b x θ - 1) ^ 0))
  ring

/-- The symbols vanish for `|x| ≥ 2R`. -/
theorem shellSymbol_off (o : Option (Fin 3)) (m : ℕ) (hx : 2 * C.R ≤ ‖x.2‖) (θ : Sphere) :
    D.shellSymbol o m x θ = 0 := by
  change D.mult o x θ * (C.χ₀ x.2 * D.wave x θ * (D.b x θ - 1) ^ m) = 0
  rw [C.zero x.2 hx,zero_mul,zero_mul,mul_zero]

include D in
theorem phys_size : 0 ≤ C.tests.phys * η ∧ C.tests.phys * η ≤ C.tests.phys := by
  have h1 := zero_le_one.trans C.tests.one_le_phys
  have h2 := D.sizes.2.2.2
  exact ⟨mul_nonneg h1 h2.1.le,mul_le_of_le_one_right h1 (h2.2.trans (by norm_num))⟩

variable (hη : η ≤ C.tests.ηsym)
include hη

/-- The bounds for `∇b` and `∇N` on the faces. -/
theorem first_gradients : D.ownNorm (fun x θ =>
      ‖D.opticalSlab.gradLength (fun q => D.b q θ) x‖ₑ) ≤ ENNReal.ofReal (C.tests.phys * η) ∧
    D.ownNorm (fun x θ => ‖Optical.PhaseSlab.size D.datum.slab x (two (D.normalGrad x θ))‖ₑ) ≤
      ENNReal.ofReal (C.tests.phys * η) :=
  ⟨le_self_add.trans (D.own_bounds hη).1,le_add_self.trans (D.own_bounds hη).1⟩

theorem lapse_slopes : D.Slopes D.frame D.b (2 + C.tests.phys) where
  smooth := D.lapse_smooth
  nonneg := add_nonneg zero_le_two (zero_le_one.trans C.tests.one_le_phys)
  le x hx θ := by
    rw [abs_of_pos (D.lapse_pos hx θ)]
    exact (D.lapse_near hx θ).2.2.trans
      (le_add_of_nonneg_right (zero_le_one.trans C.tests.one_le_phys))
  own k := (SignedPrefix.Own.of_gradient D.toSignedPrefix D.frame D.lapse_smooth
    D.phys_size.1 (D.first_gradients hη).1 k).mono
      (D.phys_size.2.trans (le_add_of_nonneg_left zero_le_two))

theorem inverse_slopes : D.Slopes D.frame (fun x θ => (D.b x θ)⁻¹) (10 + 4 * C.tests.phys) :=
  ((D.lapse_slopes hη).inv (N := 2) (fun x hx θ => by
    rw [← one_div]
    exact (D.lapse_near hx θ).2.1) two_pos).mono (le_of_eq (by ring))

theorem weight_slopes (m : ℕ) : D.Slopes D.frame (D.f m) (C.tests.phys * D.e m) where
  smooth := D.f_smooth m
  nonneg := mul_nonneg (zero_le_one.trans C.tests.one_le_phys) (D.e_pos m).le
  le _ hx θ := D.le_of_sup (mul_nonneg (zero_le_one.trans C.tests.one_le_phys) (D.e_pos m).le)
    (le_self_add.trans ((D.own_bounds hη).2 m)) hx θ
  own k := SignedPrefix.Own.of_gradient D.toSignedPrefix D.frame (D.f_smooth m)
    (mul_nonneg (zero_le_one.trans C.tests.one_le_phys) (D.e_pos m).le)
      (le_add_self.trans ((D.own_bounds hη).2 m)) k

theorem mult_slopes : ∀ o, D.Slopes D.frame (D.mult o) C.multConstant
  | none => (SignedPrefix.Slopes.one D.toSignedPrefix D.frame).mono <| by
    have h1 := zero_le_one.trans C.tests.one_le_phys
    have h2 := pow_nonneg (zero_le_one.trans C.one_le_K) 3
    rw [PhysicalChoices.multConstant]
    linarith
  | some k => by
    have h1 := zero_le_one.trans C.tests.one_le_phys
    have h2 := pow_nonneg (zero_le_one.trans C.one_le_K) 3
    refine ⟨D.mult_smooth (some k),C.constants_nonneg.1,fun x hx θ => ?_,fun i => ?_⟩
    · refine (D.mult_le hx θ (some k)).trans ?_
      rw [PhysicalChoices.multConstant]
      linarith
    · have h3 := D.normalEntry_own D.frame D.phys_size.1 (D.first_gradients hη).2 i k
      have h4 := SignedPrefix.Own.sum Finset.univ fun l _ => (D.entry_own i k l).mul
        (D.component_smooth D.frame l) zero_le_one fun x hx θ => D.component_le D.frame hx θ l
      refine ((h3.add h4).congr fun x hx θ => D.component_slope D.frame hx θ i k).mono ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have h5 := D.phys_size.2
      have h6 : C.K ^ 3 * η ≤ C.K ^ 3 :=
        mul_le_of_le_one_right h2 (D.sizes.2.2.2.2.trans (by norm_num))
      rw [PhysicalChoices.multConstant]
      push_cast
      linarith

/-- The size of `bq = -m f_p`. -/
theorem lapseSymbol_slopes (o : Option (Fin 3)) (m : ℕ) : D.Slopes D.frame
    (fun x θ => D.b x θ * D.shellSymbol o m x θ) (C.lapseConstant * D.e m) := by
  refine (((D.mult_slopes hη o).mul (D.weight_slopes hη m)).neg.congr fun x hx θ => ?_).mono
    (le_of_eq ?_)
  · rw [D.f_eq hx θ m,shellSymbol]
    ring
  · rw [PhysicalChoices.lapseConstant]
    ring

/-- The size of `q = b⁻¹(bq)`. -/
theorem shellSymbol_slopes (o : Option (Fin 3)) (m : ℕ) :
    D.Slopes D.frame (D.shellSymbol o m) (C.symbolConstant * D.e m) := by
  refine (((D.inverse_slopes hη).mul (D.lapseSymbol_slopes hη o m)).congr fun x hx θ => ?_).mono
    (le_of_eq ?_)
  · rw [inv_mul_cancel_left₀ (D.lapse_pos hx θ).ne']
  · rw [PhysicalChoices.symbolConstant]
    ring

/-- The common bounds of step 2. -/
theorem shell_symbols (o : Option (Fin 3)) (m : ℕ) :
    D.Slopes D.frame (D.shellSymbol o m) (C.shellConstant * D.e m) ∧
    D.Slopes D.frame (fun x θ => D.b x θ * D.shellSymbol o m x θ) (C.shellConstant * D.e m) ∧
    D.Slopes D.frame (fun x θ => D.rho x * D.shellSymbol o m x θ) (C.shellConstant * D.e m) ∧
    D.Own (D.divN (D.shellSymbol o m)) (C.shellConstant * D.e m) ∧
    D.Own (D.divN fun x θ => D.b x θ * D.shellSymbol o m x θ) (C.shellConstant * D.e m) := by
  obtain ⟨-,h2,h3,h4⟩ := C.constants_nonneg
  have h1 := zero_le_one.trans C.tests.one_le_phys
  have he := (D.e_pos m).le
  have k1 : 0 ≤ 2 * ((C.K ^ 2 + SignedPrefix.densityConstant C.toPrefixChoices) *
    C.symbolConstant) := by positivity
  have k2 : 0 ≤ 3 * (1 + C.tests.phys) * C.lapseConstant := by positivity
  have k3 : 0 ≤ 3 * (1 + C.tests.phys) * C.symbolConstant := by positivity
  have hq := D.shellSymbol_slopes hη o m
  have hb := D.lapseSymbol_slopes hη o m
  have hi : D.inputSize ≤ 1 := by
    have h5 := D.sizes
    linarith [h5.2.1,h5.2.2.1,h5.2.2.2.2]
  have hN := (D.first_gradients hη).2
  have hP := D.phys_size
  have hd {z : ℝ × Space → Sphere → ℝ} {M : ℝ} (hz : D.Slopes D.frame z (M * D.e m)) :
      D.Own (D.divN z) (3 * (1 + C.tests.phys) * M * D.e m) := by
    refine (D.divN_own D.frame hP.1 hN hz).mono ?_
    rw [mul_assoc _ M]
    exact mul_le_mul_of_nonneg_right (by linarith [hP.2]) hz.nonneg
  refine ⟨hq.mono (mul_le_mul_of_nonneg_right ?_ he),hb.mono (mul_le_mul_of_nonneg_right ?_ he),
    ((D.rho_slopes D.frame hi).mul hq).mono ?_,(hd hq).mono (mul_le_mul_of_nonneg_right ?_ he),
    (hd hb).mono (mul_le_mul_of_nonneg_right ?_ he)⟩
  · rw [PhysicalChoices.shellConstant]
    linarith
  · rw [PhysicalChoices.shellConstant]
    linarith
  · refine (le_of_eq (by ring : _ = 2 * ((C.K ^ 2 + SignedPrefix.densityConstant
      C.toPrefixChoices) * C.symbolConstant) * D.e m)).trans (mul_le_mul_of_nonneg_right ?_ he)
    rw [PhysicalChoices.shellConstant]
    linarith
  · rw [PhysicalChoices.shellConstant]
    linarith
  · rw [PhysicalChoices.shellConstant]
    linarith

end PhysicalData

end Curvature.Aggregation
