import Curvature.Optical.Massive.Correction.Bilinear
import Curvature.Optical.Massive.Correction.Increment.Operator
import Curvature.Optical.Massive.FaceTraces

/-!
# The mixed error of the actual corrected inverse

For `st:a16-massive:correction` the integrated gradient and tensor
terms have a common bound. Both smooth coefficients come from the
face energy. The resulting joint error agrees on a common full set
of times with the rate formula for any weak spatial gradient of the
solution, without choosing its representative in advance.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Bilinear

open Sharp (X time slab Cutoff)
open Sharp.Euclidean (energy)
open EnergyProduct (Base restrict)
open Sobolev (L2Class Hs Gradient HasWeakGradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open FaceTraces (CovectorData Data Estimates System V G H tensor tensor_ae)
open FaceTraces.Inputs (inputCost inputCost_nonneg)

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {s C₀ h η : ℝ} (F : Face C₀ h η s E Y) (hc : h + η ≤ (2*C₀)⁻¹)
    (χ : Cutoff) {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] {D : Block W}

def applyCost (D : Block W) (C₀ : ℝ) :=
  cost D C₀ * (inputCost C₀ (0+2) + inputCost C₀ (0+1))

omit [CompleteSpace W] in
theorem applyCost_nonneg (D : Block W) (h₀ : 1 ≤ C₀) : 0 ≤ applyCost D C₀ :=
  mul_nonneg (cost_nonneg D h₀) (add_nonneg (inputCost_nonneg h₀ _) (inputCost_nonneg h₀ _))

theorem kappa_eq (t : Time s) (x : X) :
    kappa F.toSetting (t,x) =
      (WithLp.toLp 2 fun i => CutTrace.first F.toSetting F.kappaBar i (t,x) : X) :=
  PiLp.ext (kappa_apply F.toSetting (t,x))

include hc in
private theorem face_coefficients :
    Nonempty (EnergySpace.Components s (F.list F.χ)) ∧
    Nonempty (EnergySpace.Components s (F.list F.zeta)) ∧
    energy s (F.list F.χ) + energy s (F.list F.zeta) ≤
      ENNReal.ofReal ((inputCost C₀ (0+2) + inputCost C₀ (0+1)) * η) := by
  have ha := FaceTraces.Inputs.energy_bound F hc
    (Commutator.list_smooth F.toSetting (CutTrace.chi_smooth F.toSetting))
    (FaceTraces.Inputs.chi_size F)
  have hb := FaceTraces.Inputs.energy_bound F hc
    (Commutator.list_smooth F.toSetting F.zeta_smooth) (FaceTraces.Inputs.zeta_size F)
  have hη := FaceTraces.Inputs.eta_nonneg F
  refine ⟨(EnergySpace.components_iff F.time.1).mp
    ((Sharp.Euclidean.energy_finite_iff _).mp (ha.trans_lt ENNReal.ofReal_lt_top)),
    (EnergySpace.components_iff F.time.1).mp
    ((Sharp.Euclidean.energy_finite_iff _).mp (hb.trans_lt ENNReal.ofReal_lt_top)),
    (add_le_add ha hb).trans_eq ?_⟩
  rw [add_mul,ENNReal.ofReal_add (mul_nonneg (inputCost_nonneg F.one _) hη)
    (mul_nonneg (inputCost_nonneg F.one _) hη)]

variable {C B m N R : ℝ} {M : ∀ t, Graph.Models D ((F.family hc).slice t) C}
    {z k : CovectorData s B} (S : System (F.family hc) M (Λ D) z)
    (d : Data s W m) (est : Estimates S k d N)
    (hz : ∀ t : Time s, ⇑(FaceTraces.value (z.z t)) =ᵐ[volume] fun x => Increment.zeta F.toSetting (t,x))
    (hk : ∀ t : Time s, ⇑(FaceTraces.value (k.z t)) =ᵐ[volume] fun x => kappa F.toSetting (t,x))

private theorem error_slice (t : Time s) (Ξ : V W) (p : H (G W))
    (hp : HasWeakGradient ⊤ (Hs.physical zero_le_one (S.solution d t)) p)
    (hz' : ⇑(FaceTraces.value (z.z t)) =ᵐ[volume] fun x => Increment.zeta F.toSetting (t,x))
    (hk' : ⇑(FaceTraces.value (k.z t)) =ᵐ[volume] fun x => kappa F.toSetting (t,x)) :
    (fun x => error D (F.n (t,x)) (F.list F.χ (t,x)) (S.gradient d t x)
      (tensor (z.z t) (S.solution d t) x) (tensor (k.z t) (S.solution d t) x)
      (Increment.zeta F.toSetting (t,x)) (Hs.physical zero_le_one Ξ x)) =ᵐ[volume]
      fun x => Increment.rates F.toSetting D (Hs.physical zero_le_one (S.solution d t) x)
        (p x) (t,x) - b D (Increment.zeta F.toSetting (t,x)) (Hs.physical zero_le_one Ξ x) := by
  filter_upwards [Increment.rows_ae F hc D (M := M) hp t,tensor_ae (z.z t) (S.solution d t),
    tensor_ae (k.z t) (S.solution d t),hz',hk'] with x hg h₁ h₂ hx hx'
  change S.gradient d t x = _ at hg
  rw [hg,h₁,h₂,FaceTraces.pair,FaceTraces.pair,hx,hx',error_eq]

include est hz hk in
theorem apply_estimates {Ξ : Time s → V W} (hΞ : MemLp Ξ 2 (intervalMeasure s))
    (hb : eLpNorm Ξ 2 (intervalMeasure s) ≤ ENNReal.ofReal R) (hN : 0 ≤ N) (hR : 0 ≤ R) :
    ∃ v : Base → G W, MemLp v 2 (slab s) ∧
      Xq χ .two (restrict s v) ≤ ENNReal.ofReal (applyCost D C₀ * η * (N + R)) ∧
      ∀ᵐ t : Time s ∂intervalMeasure s, ∀ p : H (G W),
        HasWeakGradient ⊤ (Hs.physical zero_le_one (S.solution d t)) p →
          (fun x => v (t,x)) =ᵐ[volume] fun x =>
            Increment.rates F.toSetting D (Hs.physical zero_le_one (S.solution d t) x)
              (p x) (t,x) - b D (Increment.zeta F.toSetting (t,x))
                (Hs.physical zero_le_one (Ξ t) x) := by
  obtain ⟨⟨dχ⟩,⟨dζ⟩,hd⟩ := face_coefficients F hc
  obtain ⟨g,u,y,y',hg,_,hy,hy',he,hn⟩ := est.bulk
  obtain ⟨v,hv,_,hve,hvn⟩ := paths F hc χ D dχ dζ hg hy hy' hΞ
  refine ⟨v,hv,?_,?_⟩
  · have hs : eLpNorm g 2 (intervalMeasure s) + eLpNorm y 2 (intervalMeasure s) +
        eLpNorm y' 2 (intervalMeasure s) + eLpNorm Ξ 2 (intervalMeasure s) ≤
        ENNReal.ofReal (N + R) := by
      rw [ENNReal.ofReal_add hN hR]
      exact add_le_add ((add_le_add (add_le_add le_self_add le_rfl) le_rfl).trans hn) hb
    refine (le_add_self.trans (le_self_add.trans hvn)).trans
      ((mul_le_mul' (mul_le_mul_right hd _) hs).trans_eq ?_)
    have hη := FaceTraces.Inputs.eta_nonneg F
    have hc₀ := cost_nonneg D F.one
    rw [← ENNReal.ofReal_mul hc₀,← ENNReal.ofReal_mul
      (mul_nonneg hc₀ (mul_nonneg (add_nonneg (inputCost_nonneg F.one _)
        (inputCost_nonneg F.one _)) hη)),applyCost]
    simp only [mul_assoc]
  · filter_upwards [he,hve] with t ht ht' p hp
    rw [ht.1,ht.2.2.1,ht.2.2.2] at ht'
    exact ht'.trans (error_slice F hc S d t (Ξ t) p hp (hz t) (hk t))

end Curvature.Optical.Massive.Correction.Bilinear
