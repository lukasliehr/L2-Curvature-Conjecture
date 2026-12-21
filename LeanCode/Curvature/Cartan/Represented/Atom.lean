import Curvature.Cartan.Represented.Joint
import Curvature.Cartan.Represented.Line

/-!
# Measurable atoms and the bound on each normal line

Part 18, Definition 122.11 (`st:cartan-wave:represented`). The
differentiated atom vanishes off the cut interior. The phase itself
uses the larger cut for its choice of representative.
-/

open Filter MeasureTheory Set Module TopologicalSpace IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Cartan.PhaseFamily
open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M]
    {h : ReferenceSlab C J a b Φ} {C₀ : ℝ} {ν : Measure Γ} (P : PhaseFamily h C₀ ν)
    (γ : Γ) (w : Sphere) (i : Fin 4)

def phase (p : M) := (t ⁻¹' P.cut γ).indicator (P.u γ w) p

def derivative (p : M) :=
  (t ⁻¹' interior (P.cut γ)).indicator (Connection.D I (C.e i) (P.u γ w)) p

def atom (q : ℝ → ℂ) (p : M) : ℂ :=
  Complex.I * P.derivative γ w i p * q (P.phase γ w p)

theorem atom_zero (q : ℝ → ℂ) {p : M} (hp : t p ∉ interior (P.cut γ)) :
    P.atom γ w i q p = 0 := by
  rw [atom,derivative,indicator_of_notMem (show p ∉ t ⁻¹' interior (P.cut γ) from hp),
    Complex.ofReal_zero,mul_zero,zero_mul]

theorem atom_eq (q : ℝ → ℂ) {p : M} (hp : t p ∈ interior (P.cut γ)) :
    P.atom γ w i q p =
      Complex.I * Connection.D I (C.e i) (P.u γ w) p * q (P.u γ w p) := by
  rw [atom,phase,derivative,indicator_of_mem (show p ∈ t ⁻¹' P.cut γ from (show t p ∈ P.cut γ from interior_subset hp)),
    indicator_of_mem (show p ∈ t ⁻¹' interior (P.cut γ) from hp)]

theorem atom_measurable {q : ℝ → ℂ} (hq : Measurable q) :
    Measurable (P.atom γ w i q) :=
  (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    ((P.measurable_deriv i).comp (measurable_prodMk_left (x := (γ,w)))))).mul
      (hq.comp (P.measurable_u.comp (measurable_prodMk_left (x := (γ,w)))))

variable {c : Coefficients ν}

def field (Q : Plancherel.Joint c) (z : Γ × Sphere) :=
  P.atom z.1 z.2 i (Q.fibre z)

theorem field_measurable (Q : Plancherel.Joint c) :
    Measurable (Function.uncurry (P.field i Q)) :=
  (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (P.measurable_deriv i))).mul
    (Q.measurable.comp (measurable_fst.prodMk P.measurable_u))

theorem atom_line (x : Leaf J t a) (q : ℝ → ℂ) :
    (∫⁻ s in J.carrier, ‖P.atom γ w i q (Φ (s,x))‖ₑ ^ 2 *
      ENNReal.ofReal (lapse I g t (Φ (s,x)))) ≤ ENNReal.ofReal C₀ * ∫⁻ v, ‖q v‖ₑ ^ 2 := by
  let G (s : ℝ) := ENNReal.ofReal C₀ *
    (ENNReal.ofReal |P.speed γ w x s| * ‖q (P.path γ w x s)‖ₑ ^ 2)
  calc
    _ ≤ ∫⁻ s in J.carrier, (interior (P.cut γ)).indicator G s := by
      refine setLIntegral_mono' J.connected.measurableSet fun s hs => ?_
      have he := h.product.level s hs x
      by_cases hi : s ∈ interior (P.cut γ)
      · let p := Φ (s,x)
        have hp : t p ∈ interior (P.cut γ) := he.symm ▸ hi
        have hB := P.positive γ w p hp
        have hn := h.slab.lapse_pos p
        have hc := zero_lt_one.trans_le P.one_le
        have hb : (P.B γ w p)⁻¹ ≤ C₀ := (inv_le_comm₀ hB hc).mpr (P.bounds _ _ _ hp).1
        let d := Connection.D I (C.e i) (P.u γ w) p
        have hd : |d| ≤ (P.B γ w p)⁻¹ := P.derivative_le _ _ _ hp i
        have hw : |d|^2 * lapse I g t p ≤ C₀ * |P.speed γ w x s| := by
          have hh : |P.speed γ w x s| = lapse I g t p * (P.B γ w p)⁻¹ :=
            (abs_neg _).trans (abs_of_pos (mul_pos hn (inv_pos.mpr hB)))
          rw [hh,mul_left_comm C₀,mul_comm (lapse _ _ _ _),sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hd.trans hb) hd (abs_nonneg _) hc.le) hn.le
        rw [indicator_of_mem hi, P.atom_eq _ _ _ _ hp]
        change ‖Complex.I * (d:ℂ) * q (P.u γ w p)‖ₑ ^ 2 * ENNReal.ofReal (lapse I g t p) ≤ _
        have hd' : ‖(d:ℂ)‖ₑ = ENNReal.ofReal |d| := by rw [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs]
        rw [enorm_mul,enorm_mul,show ‖Complex.I‖ₑ = 1 by rw [← ofReal_norm,Complex.norm_I,ENNReal.ofReal_one],
          one_mul,hd',mul_pow,mul_right_comm,← ENNReal.ofReal_pow (abs_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        unfold G
        rw [← mul_assoc,← ENNReal.ofReal_mul hc.le]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hw) _
      · rw [P.atom_zero _ _ _ _ (by rwa [he]), enorm_zero, zero_pow two_ne_zero, zero_mul]
        exact zero_le
    _ = ∫⁻ s in interior (P.cut γ), G s := by
      rw [lintegral_indicator isOpen_interior.measurableSet,
        Measure.restrict_restrict_of_subset (interior_subset.trans (P.cut_sub γ))]
    _ ≤ _ := by
      unfold G
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (P.line_bound γ w x q) _

end Curvature.Cartan.PhaseFamily
