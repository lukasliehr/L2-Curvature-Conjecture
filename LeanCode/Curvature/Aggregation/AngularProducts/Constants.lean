import Curvature.Aggregation.CapInputs.NormalPair
import Curvature.Aggregation.Prepared.Margins

/-!
# The constants of the ordered products

Definition `st:angular:products`, the numbers which precede the prefix and the spectral indices. The
bound of the label interval, `K₁ ≥ 1`, the individual bounds and the bases of the individual, the
transport and the ray records come first. Then `A` dominates the chord constant `K_ch` and all these
bases, and at the end the aperture `c_*` satisfies the margins of the section field.
-/

open Set
noncomputable section

namespace Curvature.Aggregation

open CapInputs (NormalConstants SingleConstants)

/-- The constants of the ordered products. The inherited numbers are the constants `single` of the
individual caps, the bound `ℓ` of the label interval, the chord constant `K = K_ch`, the base `A`,
the weight constant `C`, the threshold `r₀ = r_*`, and the bounds `K₁` and `K_b`. -/
structure ProductConstants extends NormalConstants where
  /-- The constants `K_f` and `R_aff` of the ordinary face data. -/
  Kf : ℝ
  Raff : ℝ
  /-- The comparison constant and the split constant `K_sh` of the transport records. -/
  Ktr : ℝ
  Ksh : ℝ
  /-- The base and the prefactor of the four radial estimates of the transport records. -/
  A₀ : ℝ
  C₀ : ℝ
  /-- The bound `C_sec` of the symbols on the sections and along the rays. -/
  Csec : ℝ
  one_le_Kf : 1 ≤ Kf
  one_le_Raff : 1 ≤ Raff
  one_le_Ktr : 1 ≤ Ktr
  one_le_Ksh : 1 ≤ Ksh
  one_le_A₀ : 1 ≤ A₀
  one_le_C₀ : 1 ≤ C₀
  one_le_Csec : 1 ≤ Csec
  /-- `K_f ≤ K_ch`. -/
  Kf_le : Kf ≤ K
  /-- `A` dominates the bases of the transport, the ray and the individual records. -/
  Ktr_le : Ktr ≤ A
  A₀_le : A₀ ≤ A
  single_le_A : single.A ≤ A

namespace ProductConstants

variable (κ : ProductConstants)

/-- All constants are at least one, and `A` dominates `K_ch`. -/
theorem one_le : 1 ≤ κ.K ∧ 1 ≤ κ.A ∧ κ.K ≤ κ.A ∧ 1 ≤ κ.K₁ ∧ 1 ≤ κ.C ∧ 1 ≤ κ.r₀ ∧ 1 ≤ κ.Kb :=
  ⟨κ.one_le_K,κ.one_le_A,κ.K_le_A,κ.one_le_K₁,κ.one_le_C,κ.one_le_r₀,κ.one_le_Kb⟩

/-- The order of the choices. The length bound, the threshold `r_*`, the individual bounds and the
bases are arbitrary. After them `K_ch` is any number which dominates `K_f` and the individual chord
constant, and `A` is any number which dominates `K_ch` and the bases. Then all sufficiently small
apertures satisfy the margins, below any given positive bound. -/
theorem exists_constants (s : SingleConstants) {ℓ K₁ Kb C₁ r Kf Raff Ktr Ksh A₀ C₀ Csec : ℝ}
    (h₁ : 1 ≤ K₁) (hb : 1 ≤ Kb) (hC : 1 ≤ C₁) (hr : 1 ≤ r) (hf : 1 ≤ Kf) (ha : 1 ≤ Raff)
    (ht : 1 ≤ Ktr) (hs : 1 ≤ Ksh) (hA₀ : 1 ≤ A₀) (hC₀ : 1 ≤ C₀) (hc : 1 ≤ Csec) :
    ∀ Kch, max Kf s.K ≤ Kch → ∀ A, max Kch (max s.A (max Ktr A₀)) ≤ A →
      ∃ κ : ProductConstants, (κ.single = s ∧ κ.ℓ = ℓ ∧ κ.K₁ = K₁ ∧ κ.Kb = Kb ∧ κ.C = C₁ ∧
          κ.r₀ = r) ∧ (κ.Kf = Kf ∧ κ.Raff = Raff ∧ κ.Ktr = Ktr ∧ κ.Ksh = Ksh ∧ κ.A₀ = A₀ ∧
          κ.C₀ = C₀ ∧ κ.Csec = Csec) ∧ κ.K = Kch ∧ κ.A = A ∧
        ∀ c₁ : ℝ, 0 < c₁ → ∃ c₂ ∈ Ioc (0:ℝ) (1/8), c₂ ≤ c₁ ∧
          ∀ caps : CapConstants, caps.r = κ.r₀ → caps.c ≤ c₂ → Margins caps κ.Kf κ.K κ.A := by
  intro Kch hK A hA
  obtain ⟨h2,h3⟩ := max_le_iff.mp hK
  obtain ⟨h4,h5⟩ := max_le_iff.mp hA
  obtain ⟨h6,h7⟩ := max_le_iff.mp h5
  obtain ⟨h8,h9⟩ := max_le_iff.mp h7
  exact ⟨{
    single := s
    ℓ := ℓ
    K := Kch
    A := A
    C := C₁
    single_le := h3
    K_le_A := h4
    one_le_C := hC
    r₀ := r
    one_le_r₀ := hr
    K₁ := K₁
    one_le_K₁ := h₁
    Kb := Kb
    one_le_Kb := hb
    Kf := Kf
    Raff := Raff
    Ktr := Ktr
    Ksh := Ksh
    A₀ := A₀
    C₀ := C₀
    Csec := Csec
    one_le_Kf := hf
    one_le_Raff := ha
    one_le_Ktr := ht
    one_le_Ksh := hs
    one_le_A₀ := hA₀
    one_le_C₀ := hC₀
    one_le_Csec := hc
    Kf_le := h2
    Ktr_le := h8
    A₀_le := h9
    single_le_A := h6 },⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,
    fun _ hc₁ => Margins.exists_aperture hf h2 h4 hr hc₁⟩

end ProductConstants
end Curvature.Aggregation
