import Curvature.Optical.Buffer.Assembly.CapTransfer
import Curvature.Optical.Buffer.Assembly.Excess
import Curvature.Optical.Buffer.Assembly.RecordBounds
import Curvature.Optical.Buffer.Heat.OneForms

/-!
# Angular sectors and caps for a prefix with a residual of the shear

Steps 1 to 3 of `st:a19-angular-assembly:main` without the localized shear estimates. All constants
are chosen from the preparation, the exponents, `r_*` and the coefficient of the residual. The base
is `C₁ = max(2,B₀,C_ray)` with `B₀ = 6H`, and the largest cap size is the minimum of the aperture of
the fixed data, `1/512`, `r_*/(192C₁e^K)` and `1/(2C₁e^K)`. The only input which is not proved here
is the residual `Y°` of the split, in the form `AngularPrefix.Residual`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (amplitude chiHat flatVolume slabVolume)
open SlabCalculus (box)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-! ### Larger constants -/

namespace AngularCap

variable {P : Preparation p₀} {F : CapChoices} {S h η I₀ cs : ℝ} {j : ℕ}
    {D : AngularCap P F S h η I₀ cs j} {C C' B₀ C₁ C₁' Kr : ℝ}

theorem FixedEstimates.enlarge (H : D.FixedEstimates C B₀) (hC : C ≤ C') :
    D.FixedEstimates C' B₀ :=
  ⟨H.C_pos.trans_le hC,H.one_le_B₀,fun ν f => (H.bounds ν f).transfer (Agree.refl _) H.C_pos.le
    (zero_le_one.trans H.one_le_B₀) (norm_nonneg f) hC le_rfl⟩

theorem RayEstimates.enlarge (H : D.RayEstimates C C₁ Kr) (hC : C ≤ C') (h₁ : C₁ ≤ C₁') :
    D.RayEstimates C' C₁' Kr := by
  have hc := D.cs_mem.1
  have h0 := H.C_pos
  have h1 := H.one_le_C₁
  refine ⟨h0.trans_le hC,h1.trans h₁,H.one_le_Kr,fun ν f a ha q k => ?_⟩
  refine (H.bounds ν f a ha q k).trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 := norm_nonneg f
  have h3 : 0 ≤ C' := h0.le.trans hC
  gcongr

end AngularCap

/-! ### The largest cap size -/

/-- The three margins of the theorem for the cap size. -/
theorem cap_margins {a C₁ Kr r : ℝ} (ha : 0 < a) (h1 : 1 ≤ C₁) (hr : 1 ≤ r) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ a ∧ c₀ ≤ 1/512 ∧ 192*C₁*Real.exp Kr*c₀ ≤ r ∧
      2*C₁*Real.exp Kr*c₀ ≤ 1 := by
  have h0 : 0 < C₁ := zero_lt_one.trans_le h1
  have he := Real.exp_pos Kr
  have h2 : 0 < 192*C₁*Real.exp Kr := by positivity
  have h3 : 0 < 2*C₁*Real.exp Kr := by positivity
  refine ⟨min a (min (1/512) (min (r/(192*C₁*Real.exp Kr)) (1/(2*C₁*Real.exp Kr)))),
    by positivity,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_,?_⟩
  · rw [mul_comm,← le_div_iff₀ h2]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · rw [mul_comm,← le_div_iff₀ h3]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

namespace AngularPrefix

variable {P : AngularChoices p₀} {S h η : ℝ} (D : AngularPrefix P S h η)

/-- The angular record over the buffer of a prefix. Its actual size is that of the cap input. -/
def capRecord (F : CapChoices) {cs : ℝ} (j : ℕ) (hc : cs ∈ Ioc 0 (aperture P.toPreparation P.I₀)) :
    AngularCap P.toPreparation F S h η P.I₀ cs j where
  toPreparedBuffer := D.buffer
  η_pos := D.size.1
  size_le := D.capSize.trans (min_le_right _ _)
  cs_mem := hc

/-- The part of the localized shear estimates which enters the ray input: a residual `Y°` with
`|χ̂ - Y°| ≤ Cη` on the slab and `‖Y°_α - Y°_σ‖_{L⁴(dV)} ≤ Cη|α-σ|`. For the split
`X° + Y° = χ̂` of `st:fd115-2:shear-estimates` the first bound is the supremum bound of `X°`. -/
def Residual (C : ℝ) : Prop :=
  ∃ Y : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ,
    (∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ, PhaseSlab.size D.buffer.slab p
      (two (chiHat D.buffer.phase p θ) - Y p θ) ≤ C*η) ∧
    ∀ θ ν : Sphere, eLpNorm (fun p => PhaseSlab.size D.buffer.slab p (Y p θ - Y p ν)) 4
      (slabVolume D.buffer.slab) ≤ ENNReal.ofReal (C*η*‖(θ : Space) - ν‖)

variable {D} {C : ℝ}

/-- A split `X° + Y° = χ̂` on the slab with the supremum bound of `X°` and the increments of `Y°`
gives the residual. -/
theorem Residual.of_split (hC : 0 ≤ C) (X Y : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (he : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
      X p θ + Y p θ = two (chiHat D.buffer.phase p θ))
    (hX : (⨆ p ∈ Icc 0 S ×ˢ (univ : Set Space), ⨆ θ,
      ENNReal.ofReal (PhaseSlab.size D.buffer.slab p (X p θ))) ≤ ENNReal.ofReal (C*η))
    (hY : ∀ θ ν : Sphere, eLpNorm (fun p => PhaseSlab.size D.buffer.slab p (Y p θ - Y p ν)) 4
      (slabVolume D.buffer.slab) ≤ ENNReal.ofReal (C*η*‖(θ : Space) - ν‖)) : D.Residual C := by
  refine ⟨Y,fun p hp θ => ?_,hY⟩
  rw [← he p hp θ,add_sub_cancel_right]
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC D.size.1.le)).mp (le_trans ?_ hX)
  exact (le_iSup (fun θ => ENNReal.ofReal (PhaseSlab.size D.buffer.slab p (X p θ))) θ).trans
    (le_iSup₂ (f := fun p (_ : p ∈ Icc 0 S ×ˢ (univ : Set Space)) => ⨆ θ,
      ENNReal.ofReal (PhaseSlab.size D.buffer.slab p (X p θ))) p ⟨hp,mem_univ _⟩)

private theorem cut_sum {V : Type*} [AddCommGroup V] [Module ℝ V] (r : ℝ) (x y : V) :
    r • x + (1 - r) • y + r • (y - x) = y := by
  module

/-- The localized fields `X° = ιX + (1-ι)χ̂` and `Y° = ι(χ̂ - X)` of a field X are such a split. -/
theorem Residual.of_cut (hC : 0 ≤ C) (X : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (hX : (⨆ p ∈ Icc 0 S ×ˢ (univ : Set Space), ⨆ θ,
      ENNReal.ofReal (PhaseSlab.size D.buffer.slab p (P.ι p.2 • X p θ +
        (1 - P.ι p.2) • two (chiHat D.buffer.phase p θ)))) ≤ ENNReal.ofReal (C*η))
    (hY : ∀ θ ν : Sphere, eLpNorm (fun p => PhaseSlab.size D.buffer.slab p
      (P.ι p.2 • (two (chiHat D.buffer.phase p θ) - X p θ) -
        P.ι p.2 • (two (chiHat D.buffer.phase p ν) - X p ν))) 4 (slabVolume D.buffer.slab) ≤
          ENNReal.ofReal (C*η*‖(θ : Space) - ν‖)) : D.Residual C := by
  refine Residual.of_split hC (fun p θ => P.ι p.2 • X p θ +
    (1 - P.ι p.2) • two (chiHat D.buffer.phase p θ))
      (fun p θ => P.ι p.2 • (two (chiHat D.buffer.phase p θ) - X p θ)) (fun p _ θ => ?_) hX hY
  exact cut_sum _ _ _

end AngularPrefix

/-- The conclusions of `st:a19-angular-assembly:main` for one angular record, except the localized
shear estimates. -/
structure AngularCap.SectorEstimates {P : Preparation p₀} {F : CapChoices} {S h η I₀ cs : ℝ}
    {j : ℕ} (K : AngularCap P F S h η I₀ cs j) (Cζ Cσ : ℝ) (Ca : ℝ → ℝ) (C B₀ C₁ Kr : ℝ) :
    Prop where
  coefficients : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ, |K.b p θ - 1| ≤ 1/128 ∧
    amplitude K.phase p θ = -box K.slab (K.phase.phase θ) p
  volume : slabVolume K.slab ≤ flatVolume K.slab ∧
    flatVolume K.slab ≤ (2:ℝ≥0∞) • slabVolume K.slab
  heat : K.HeatEstimates Cζ
  symbols : K.SymbolEstimates Cσ Ca
  wave : (⨆ p ∈ Icc 0 S ×ˢ (univ : Set Space), ⨆ θ, ‖-box K.slab (K.phase.phase θ) p‖ₑ) +
    (⨆ θ, (K.ownNorm 2 θ (fun q => ‖-box K.slab (K.phase.phase θ) q‖ₑ) +
      K.ownNorm 2 θ (fun q => ‖PhaseSlab.size K.slab q (one
        (diff (Time.Domain.closedInterval K.pos)
          (fun q => -box K.slab (K.phase.phase θ) q) q))‖ₑ))) ≤ ENNReal.ofReal (Cσ*η)
  fixed : K.FixedEstimates C B₀
  rays : K.RayEstimates C C₁ Kr

namespace AngularPrefix

/-- All constants of `st:a19-angular-assembly:main` are chosen from the preparation, the exponents,
`r_*` and the coefficient `C_s` of the residual, with the three margins of the cap size. The
estimates hold for every angular prefix which has a residual with this coefficient. -/
theorem sector_estimates (P : AngularChoices p₀) (F : CapChoices) {Cs : ℝ} (hs : 0 ≤ Cs) :
    ∃ (c₀ Cζ Cσ C B₀ C₁ Kr : ℝ) (Ca : ℝ → ℝ),
      (0 < c₀ ∧ c₀ ≤ 1/512 ∧ 192*C₁*Real.exp Kr*c₀ ≤ F.r ∧ 2*C₁*Real.exp Kr*c₀ ≤ 1) ∧
      (1 ≤ B₀ ∧ B₀ ≤ C₁ ∧ 2 ≤ C₁ ∧ 1 ≤ Kr) ∧
      ∀ {S h η : ℝ} (D : AngularPrefix P S h η), h ≤ 1/(128*129) → η ≤ 1/64 → D.Residual Cs →
        c₀ ≤ aperture P.toPreparation P.I₀ ∧
        ∀ {cs : ℝ} {j : ℕ} (K : AngularCap P.toPreparation F S h η P.I₀ cs j),
          K.toPreparedBuffer = D.buffer → cs ≤ c₀ → K.SectorEstimates Cζ Cσ Ca C B₀ C₁ Kr := by
  obtain ⟨Cζ,-,hζ⟩ := AngularPrefix.cutoff_torsion P
  obtain ⟨Cσ,Ca,-,-,hσ⟩ := global_symbols P
  obtain ⟨C₂,h₂,hf⟩ := fixed_estimates P F
  obtain ⟨C₃,C₄,Kr,-,-,hK,hr⟩ := ray_estimates P F (one_le_excessConst P Cs Cs)
  set B₀ := 6*P.fixedData.H with hB
  have hB₀ : 1 ≤ B₀ := by linarith [P.fixedData.one_le_H]
  have h4 : 2 ≤ max 2 (max B₀ C₄) := le_max_left _ _
  obtain ⟨c₀,k0,k1,k2,k3,k4⟩ := cap_margins (Kr := Kr) P.fixedData.aperture_mem.1
    (one_le_two.trans h4) F.one_le_r
  refine ⟨c₀,Cζ,Cσ,max C₂ C₃,B₀,max 2 (max B₀ C₄),Kr,Ca,⟨k0,k2,k3,k4⟩,
    ⟨hB₀,(le_max_left _ _).trans (le_max_right _ _),h4,hK⟩,fun {S h η} D hh hη hY => ⟨?_,
      fun {cs j} K hK' hc => ?_⟩⟩
  · refine k1.trans (((min_le_right _ _).trans (min_le_left _ _)).trans_eq ?_)
    exact D.buffer.recordAngle_eq
  · obtain ⟨Y,h5,h6⟩ := hY
    have hS := (hσ D hh).2 K hK'
    exact ⟨fun p hp θ => K.coefficients hh hp θ,K.toBufferSlab.volume_comparison,
      (hζ D).2.2 K hK',hS,hS.wave_total,
      (hf D hh K hK' (hc.trans k1)).enlarge (le_max_left _ _),
      (hr D hh hη (D.excess hh hs Y h5 h6) K hK' (hc.trans k1)).enlarge (le_max_right _ _)
        ((le_max_right _ _).trans (le_max_right _ _))⟩

end AngularPrefix
end Curvature.Optical.Buffer
