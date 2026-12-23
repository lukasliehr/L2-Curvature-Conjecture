import Curvature.Aggregation.AngularSlots.FaceProducts
import Curvature.Aggregation.AngularSlots.SharpPair

/-!
# A coefficient and a derivative on one cap

For `st:fd144-1:derivative-pair`. The product of `τ, χ, d` with `d_P f` has own `L²` norm at most
`C η e`, by the norms `L^∞_y L²_t` and `L²_y L^∞_t` on the faces, and `τ Nf` by the supremum of `τ`.
The products of `ζ, α` with either derivative have own `L^(3/2)` norm at most `C η e`. The supported
lift gives the caps of these symbols with the factor `√Λ`.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Background (holder_nonnegative)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

variable {S Kg : ℝ}

theorem holder_six_two : (6:ℝ≥0∞)⁻¹ + 2⁻¹ = (3/2)⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_div]
  norm_num

theorem holder_three_halves : (3/2 : ℝ≥0∞)⁻¹ + 3⁻¹ = 1⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_div]
  norm_num

theorem three_halves : (1:ℝ≥0∞) ≤ 3/2 ∧ (3/2 : ℝ≥0∞) ≤ 2 := by
  constructor
  · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  · refine ENNReal.div_le_of_le_mul ?_
    norm_num

namespace GeometryPair

variable {κ : GeometryConstants} {G : ChartedSlab S Kg} (P : GeometryPair κ G) (m : Fin 2)
    (e : SliceFrame G.slab)

include P in
theorem scalarSize_borel (F : SymbolData G) (s : ScalarSlot) : JointBorel S (F.scalarSize s) :=
  JointBorel.congr (Y := fun q θ => ‖F.scalarArray P.frame s q θ‖)
    (F.scalarArray_borel P.frame s).norm fun _ hq θ => (F.scalarArray_norm hq P.frame s θ).symm

/-- The own `L²` norms of `d_P f` and `Nf`. -/
theorem scalarSize_own {s : ScalarSlot} (hs : s ∈ ({.dP,.N} : Set ScalarSlot)) :
    G.own (P.B m) 2 (P.symbol.scalarSize s) ≤ ENNReal.ofReal (κ.K₁ * P.symbol.e) := by
  rcases hs with rfl | rfl
  · exact (P.geometry m).symbol_section
  · refine (G.own_mono fun q hq θ _ => ?_).trans (P.geometry m).symbol_normal
    rw [P.symbol.scalarSize_N hq,← ofReal_norm,← ofReal_norm,norm_abs_eq_norm]

/-- The length of the symbol of a slot with one coefficient. -/
theorem symbol_one_le (s : CapSlot) {C : CapField} (hf : s.fields = [C]) {q : Event}
    (hq : q.1 ∈ Icc 0 S) (θ : Sphere) : ‖s.symbol P.symbol e q θ‖ ≤
      8 * (G.size C q θ * P.symbol.scalarSize s.scalar q θ) := by
  have h := G.lapse_power hq θ s.power_mem
  rw [s.symbol_norm P.symbol e hq,hf,List.map_singleton,List.prod_singleton]
  refine mul_le_mul_of_nonneg_right h.2 (mul_nonneg (G.size_nonneg _ _ _) ?_)
  exact Canonical.len_nonneg _

/-- `τ, χ, d` on the slot of `d_P f`. -/
theorem own_screen (s : CapSlot) (hs : s.scalar = .dP) {C : CapField} (hf : s.fields = [C])
    (hC : C ∈ ({.tau,.chi,.d} : Set CapField)) : G.own (P.B m) 2 (s.symbol P.symbol e) ≤
      ENNReal.ofReal (8 * √Kg * ((κ.K₁ * P.symbol.η) * (κ.K₁ * P.symbol.e))) := by
  have hA : 0 ≤ κ.K₁ * P.symbol.η := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  refine G.own_le_of fun θ hθ v => ?_
  have h₁ := G.face_products (M := fun q => G.size C q θ)
    (Z := fun q => P.symbol.scalarSize .dP q θ) ((P.size_borel C).at_angle θ).enorm
      ((P.scalarSize_borel P.symbol .dP).at_angle θ).enorm v θ
  refine ((norm_scale (c := 8) (g := fun q => ‖G.size C q θ‖ₑ * ‖P.symbol.scalarSize .dP q θ‖ₑ)
    ((G.face_mem v θ).mono fun q hq => ?_) 2).trans (mul_le_mul' le_rfl (h₁.trans
      (mul_le_mul' le_rfl (mul_le_mul' ((P.geometry m).face C hC θ hθ v)
        ((P.geometry m).symbol_ray θ hθ v)))))).trans_eq ?_
  · have h₂ := P.symbol_one_le e s hf hq.1 θ
    rw [hs] at h₂
    rw [enorm_eq_self,← ofReal_norm,← enorm_mul,← ofReal_norm (_ * _),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (h₂.trans (mul_le_mul_of_nonneg_left (le_abs_self _)
      (by norm_num)))
  · rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num),mul_assoc 8]

/-- `τ` on the slot of either derivative. -/
theorem own_trace (s : CapSlot) (hs : s.scalar ∈ ({.dP,.N} : Set ScalarSlot))
    (hf : s.fields = [.tau]) : G.own (P.B m) 2 (s.symbol P.symbol e) ≤
      ENNReal.ofReal (8 * 1 * ((κ.K₁ * P.symbol.η) * (κ.K₁ * P.symbol.e))) := by
  have hA : 0 ≤ κ.K₁ * P.symbol.η := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  refine ((G.own_scale (c := 8 * (κ.K₁ * P.symbol.η)) (X₁ := P.symbol.scalarSize s.scalar)
    fun q hq θ hθ => ?_).trans (mul_le_mul' le_rfl (P.scalarSize_own m hs))).trans_eq ?_
  · have h₁ := P.symbol_one_le e s hf hq θ
    have h₂ := (P.geometry m).trace q hq θ hθ
    rw [G.size_tau hq] at h₁
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h₁.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul h₂ (le_abs_self _) ?_ hA) (by norm_num)
    exact Canonical.len_nonneg _
  · rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- `ζ, α` on the slot of either derivative. -/
theorem own_rough (s : CapSlot) (hs : s.scalar ∈ ({.dP,.N} : Set ScalarSlot)) {C : CapField}
    (hf : s.fields = [C]) (hC : C ∈ ({.zeta,.alpha} : Set CapField)) :
    G.own (P.B m) (3/2) (s.symbol P.symbol e) ≤
      ENNReal.ofReal (8 * 1 * ((κ.K₁ * P.symbol.η) * (κ.K₁ * P.symbol.e))) := by
  have hA : 0 ≤ κ.K₁ * P.symbol.η := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  have h₀ : C ∈ ({.tau,.chi,.d,.zeta,.alpha,.k} : Set CapField) := by
    rcases hC with rfl | rfl <;> simp
  have h₁ := G.own_holder (B := P.B m) holder_six_two (P.size_borel C)
    (P.scalarSize_borel P.symbol s.scalar)
      (X := fun q θ => G.size C q θ * P.symbol.scalarSize s.scalar q θ)
        fun q _ θ _ => (enorm_mul _ _).le
  refine ((G.own_scale (c := 8) fun q hq θ _ => ?_).trans (mul_le_mul' le_rfl (h₁.trans
    (mul_le_mul' ((P.geometry m).own C h₀ 6 (by simp)) (P.scalarSize_own m hs))))).trans_eq ?_
  · rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((P.symbol_one_le e s hf hq θ).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)))
  · rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul (by norm_num),mul_one]

/-- The supported lift of a slot with a coefficient and a derivative. -/
theorem derivative_lift (s : CapSlot) {a : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≤ 2)
    (h : G.own (P.B m) p (s.symbol P.symbol e) ≤
      ENNReal.ofReal (8 * a * ((κ.K₁ * P.symbol.η) * (κ.K₁ * P.symbol.e)))) :
    eLpNorm (P.slotCap e m s) p G.dV ≤ ENNReal.ofReal (512 * √(1 + |κ.ℓ|) * a * κ.K₁ ^ 2 *
      (P.symbol.η * P.W m s.rank * √P.spectral.Λ)) := by
  have h₁ := P.lift_face m e s.rank s.index_mem ((s.symbol_borel P.symbol e).on_cap
    P.toScalarPair m) (fun q hq θ _ hθ => s.symbol_off P.symbol e hq hθ) hp hp'
  refine (h₁.2.1.trans (h₁.1.trans (mul_le_mul' le_rfl h))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (P.lift_nonneg m _)]
  congr 1
  rw [ScalarPair.W]
  ring

/-- The cap of a derivative without coefficients. -/
theorem slotCap_derivative (s : CapSlot) (hs : s.scalar ∈ ({.dP,.N} : Set ScalarSlot))
    (hf : s.fields = []) : eLpNorm (P.slotCap e m s) 2 G.dV ≤
      ENNReal.ofReal (κ.slot Kg * (√P.spectral.Λ * P.W m s.rank)) := by
  obtain ⟨r,hr,i,hi,k,c,L,hL⟩ := s
  subst hf
  exact P.row_gradient m hr e e hi k hs

end GeometryPair

end Curvature.Aggregation.CapInputs
