import Curvature.Strategy.Provisional.Ordinary.CapRows

/-!
# Ordinary face data on a full face of the prefix

For `st:fd152-2:ordinary`. The three broad rows, the flux row and the cap rows of a face give the
rows of `st:fd109-2:ordinary-data` in every fixed-face chart. The seven energies and the five
maxima of `st:fd152-2:ordinary-bounds` are terms of the two ordinary energy estimates.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
open scoped Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry
open Optical.Cylinder (domain)
open Optical.FixedFace (chi_field defect_fields kappaBar_field kappa_field screen_tensor
  second_field slabOrientation zeroth zeta_field)
open Optical.FixedFace.Projection (one_smooth two_smooth)
open Optical.Lapse (slab)
open Optical.NormalData (Event Sign)
open Sobolev (axis classicalGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The derivatives of the components of the section metric are bounded by the derivative of the
form. -/
theorem initialGradient_le {S Λ η K s : ℝ} {B : Lapse.Data S Λ η} (F : FixedFace.Charts B K)
    (v : ℝ) (hs : s ∈ Ioc 0 S) (y : R₂) :
    F.initialGradient v y ≤ 3 * ‖fderiv ℝ ((F.plane v hs).P 0).g y‖ := by
  have hg : ((F.plane v hs).P 0).g = fun x => F.gamma v (0,x) :=
    funext fun x => F.sections_eq v hs (left_mem_Icc.mpr hs.1.le) x
  rw [hg]
  set M := fderiv ℝ (fun x => F.gamma v (0,x)) y with hM
  have he (i : Fin 2) : ‖(axis i : R₂)‖ = 1 := Sobolev.norm_axis i
  have h (i a b : Fin 2) : (M (axis i) (axis a) (axis b)) ^ 2 ≤ ‖M‖ ^ 2 := by
    refine sq_le_sq' (neg_le_of_abs_le ?_) (le_of_abs_le ?_) <;>
    · rw [← Real.norm_eq_abs]
      refine ((M (axis i) (axis a)).le_opNorm _).trans ?_
      rw [he,mul_one]
      refine ((M (axis i)).le_opNorm _).trans ?_
      rw [he,mul_one]
      exact (M.le_opNorm _).trans_eq (by rw [he,mul_one])
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hc : ∑ _i : Fin 2, ∑ _a : Fin 2, ∑ _b : Fin 2, ‖M‖^2 = 8 * ‖M‖^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have hs' : ∑ i : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, (M (axis i) (axis a) (axis b)) ^ 2 ≤
      ∑ _i : Fin 2, ∑ _a : Fin 2, ∑ _b : Fin 2, ‖M‖^2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h i a b
  refine hs'.trans ?_
  rw [hc,mul_pow]
  nlinarith only [sq_nonneg ‖M‖]

private theorem split (e₁ e₂ i s₁ s₂ s₃ s₄ u w s₅ x q : ℝ≥0∞) :
    e₁ + e₂ + (s₁ + s₂ + s₃ + s₄ + s₅) ≤
      e₁ + e₂ + i + (s₁ + s₂ + s₃ + s₄ + u + w + s₅ + x) + q := by
  have h := le_self_add (a := e₁ + e₂ + (s₁ + s₂ + s₃ + s₄ + s₅)) (b := i + u + w + x + q)
  exact h.trans_eq (by ring)

variable {S Λ d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

namespace Inputs.FaceLink

variable {I : Inputs P D hs S d z} {hc : Compared I.toFramed Λ} {a K : ℝ}
    {ha : a ∈ Icc (0:ℝ) 1} {hm : (1 + 2 * √2) * z.m ≤ a} {σ : Sign} {θ : Sphere}
    {C : FaceChart I.transported σ θ} {F : FixedFace.Charts (I.lapseData hc ha hm) K} {v : ℝ}
    (H : I.FaceLink hc ha hm C F v)
include H

local notation "𝓣" => I.transported
local notation "𝓗" => F.plane v I.full_interval

theorem slices_trace : F.Slices (traceField 𝓣 σ θ) fun q => zeroth (F.tau q) :=
  fun _ hq _ => H.opposite.trace hq

theorem slices_lapse : F.Slices (lapseField 𝓣 σ θ)
    fun q => zeroth (FixedFace.b (I.lapseData hc ha hm) F.U q - 1) := fun _ hq _ =>
  congrArg (· - 1) ((I.transported.phase_b (σ := σ) (θ := θ) hq.1).symm.trans (H.opposite.b hq))

/-- The five curvature norms are the components of the flux row. -/
theorem curvature : ∑ i, eLpNorm (fun q => F.curvatureSizes v I.full_interval q i) 2 (𝓗).ν =
    fluxRow 𝓣 (slabOrientation (I.lapseData hc ha hm)) σ θ v S := by
  have hO := H.opposite
  have hC (q) (hq : q ∈ domain S) := hO.size_curvature v I.full_interval hq
  have h₀ := H.bulk_function (G := alphaField 𝓣 σ θ) (fun q hq => (hC q hq).1) 2
  have h₁ := H.bulk_function (G := betaField 𝓣 σ θ) (fun q hq => (hC q hq).2.1) 2
  have h₂ := H.bulk_function (G := rhoField 𝓣 σ θ)
    (fun q hq => (size_scalar _).trans (hC q hq).2.2.1) 2
  have h₃ := H.bulk_function (G := sigmaField 𝓣 (slabOrientation (I.lapseData hc ha hm)) σ θ)
    (fun q hq => (size_scalar _).trans (hC q hq).2.2.2) 2
  have h₄ := H.bulk_function (G := betaBarField 𝓣 σ θ)
    (fun q hq => hO.size_betaBar v I.full_interval hq) 2
  rw [fluxRow,h₀,h₁,h₂,h₃,h₄,Fin.sum_univ_five]

theorem energy_chi : faceEnergy 𝓣 σ θ v S (chiField 𝓣 σ θ) = (𝓗).E (F.shear v) :=
  (H.energy (G := chiField 𝓣 σ θ) H.opposite.slices_chi
    (screen_tensor (chi_field _) (mem_univ θ)) (two_smooth F.nullForm_smooth)).trans
      (congrArg (𝓗).E (F.shear_eq v).symm)

theorem energy_zeta : faceEnergy 𝓣 σ θ v S (zetaField 𝓣 σ θ) = (𝓗).E (F.torsion v) :=
  H.energy (G := zetaField 𝓣 σ θ) H.opposite.slices_zeta
    (screen_tensor (zeta_field _) (mem_univ θ)) (one_smooth F.zeta_smooth)

/-- The seven energies are those of `χ` and `ζ` and of the five fields of the fixed-k estimate. -/
theorem seven : sevenEnergies 𝓣 σ θ v S =
    (𝓗).E (F.shear v) + (𝓗).E (F.torsion v) + ∑ i, (𝓗).E (F.energyField v i) := by
  have h₀ := H.energy (G := kappaField 𝓣 σ θ) (R := F.slabField 0) H.opposite.slices_kappa
    (screen_tensor (kappa_field _) (mem_univ θ)) (F.slabField_smooth 0)
  have h₁ := H.energy (G := kappaBarField 𝓣 σ θ) (R := F.slabField 1) H.opposite.slices_kappaBar
    (screen_tensor (kappaBar_field _) (mem_univ θ)) (F.slabField_smooth 1)
  have h₂ := H.energy (G := defectField 𝓣 σ θ) (R := F.slabField 2) H.opposite.slices_defect
    (screen_tensor (defect_fields _).1 (mem_univ θ)) (F.slabField_smooth 2)
  have h₃ := H.energy (G := nuField 𝓣 σ θ) (R := F.slabField 3) H.opposite.slices_nu
    (screen_tensor (defect_fields _).2 (mem_univ θ)) (F.slabField_smooth 3)
  have h₄ := H.energy (G := secondField 𝓣 σ θ) (R := F.slabField 4) H.opposite.slices_eta
    (screen_tensor (second_field _) (mem_univ θ)) (F.slabField_smooth 4)
  rw [sevenEnergies,H.energy_chi,H.energy_zeta,h₀,h₁,h₂,h₃,h₄,Fin.sum_univ_five]
  simp only [← add_assoc]
  rfl

/-- The five maxima of the chart are mixed norms of the plane energy. -/
theorem five : C.fiveMaxima v S = (𝓗).S (F.shear v) + (𝓗).S (F.torsion v) +
    (𝓗).S (F.sectionGradient v F.tau) + (𝓗).S (F.onFace v F.mass) +
      (𝓗).S (F.onFace v F.incomingLapse) := by
  have h₁ := H.maximum (fun _ hq => H.length_field (G := chiField 𝓣 σ θ) H.opposite.slices_chi hq)
  have h₂ := H.maximum (fun _ hq => H.length_field (G := zetaField 𝓣 σ θ) H.opposite.slices_zeta hq)
  have h₃ := H.maximum (fun _ hq => H.length_field (G := dTauField 𝓣 σ θ) H.opposite.slices_dTau hq)
  have h₄ := H.maximum (fun _ hq => H.length_field H.slices_mass hq)
  have h₅ := H.maximum (fun _ hq => H.length_field H.slices_incoming hq)
  rw [FaceChart.fiveMaxima,h₁,h₂,h₃,h₄,h₅,F.shear_eq]
  rfl

/-- The energies of `χ, ζ` and the five maxima are terms of the ordinary estimate. -/
theorem maxima_le : (𝓗).E (F.shear v) + (𝓗).E (F.torsion v) + C.fiveMaxima v S ≤
    F.ordinaryEnergy v I.full_interval (𝓗).ν := by
  rw [H.five]
  exact split ..

/-- The rows of the prefix on a full face give the ordinary face data of size a. -/
theorem ordinary {K₀ h : ℝ} (W : BroadBounds I.transported K₀ h z.η) (hh : h ≤ 1/1000)
    (hK : K₀ ≤ K) (hz : 32 * z.m ≤ a) (hη : z.η ≤ a)
    (hC : capRows I.transported σ θ v ≤ ENNReal.ofReal (K*a))
    (hG : eLpNorm (F.initialGradient v) 2 volume ≤ ENNReal.ofReal K) :
    FixedFace.OrdinaryFace F v S h := by
  have hO := H.opposite
  have hχ (q) (hq : q ∈ domain S) : fieldLength 𝓣 σ θ (chiField 𝓣 σ θ) (F.faceIn v q) =
      (𝓗).length (F.shear v) q := by
    rw [F.shear_eq]
    exact H.length_field (G := chiField 𝓣 σ θ) hO.slices_chi hq
  have hχt := screen_tensor (θ := θ) (chi_field (I.transported.phase σ)) (mem_univ θ)
  have hχs := two_smooth F.nullForm_smooth
  have hr := W.rays σ θ v
  rw [rayRow,H.ray hχ,
    H.ray (fun _ hq => H.length_field (G := defectField 𝓣 σ θ) hO.slices_defect hq),
    H.ray (fun _ hq => H.length_field (G := kappaBarField 𝓣 σ θ) (R := F.slabField 1)
      hO.slices_kappaBar hq),
    H.ray (fun _ hq => H.length_field (G := zetaField 𝓣 σ θ) hO.slices_zeta hq)] at hr
  have he := W.energies σ θ v
  rw [energyRow,H.energy_chi,H.energy_zeta,
    H.bulk (fun _ hq => H.length_field H.slices_trace hq),
    H.bulk (fun _ hq => H.length_field H.slices_lapse hq)] at he
  have hs' := W.shear σ θ v
  rw [shearRow,H.bulk hχ,
    H.bulk (fun _ hq => H.length_nabla (G := chiField 𝓣 σ θ) hO.slices_chi hχt hχs hq),
    H.bulk (fun _ hq => H.length_transport (G := chiField 𝓣 σ θ) hO.slices_chi hχt hχs hq),
    ← F.shear_eq] at hs'
  have hc' := hC
  rw [H.cap_rows] at hc'
  have hK₀ : 0 ≤ K₀ := zero_le_one.trans W.one
  exact {
    time := I.full_interval
    small := ⟨W.nonneg,hh⟩
    metric := hG
    ray := ((le_self_add.trans le_self_add).trans le_self_add).trans hr
    initial := ((((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add).trans
      le_self_add).trans hc'
    energy := hs'
    rays := hr
    energies := he.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
      (mul_le_mul hK hη z.η_mem.1.le (hK₀.trans hK))))
    curvature := H.curvature.le.trans ((I.flux _ σ θ v).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (by norm_num) z.m_mem.1.le).trans hz)))
    caps := hc' }

end Inputs.FaceLink

end Curvature.Strategy.Provisional
