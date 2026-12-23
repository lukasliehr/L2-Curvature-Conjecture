import Curvature.LowReference.Bilinear.Pointwise
import Curvature.ProductSlab.Sources.Arrays
import Curvature.Recovery.Datum.FaceSections

/-!
# Cross products with the unit normal of a section

For `st:fd180-2:bilinear`. The multiplier of the entry `B_l` in `(curl B) ∂φ` is
`V_l^a = ∑ᵢ ε_{ial} eᵢφ`. Its contraction with the unit gradient `N` of a phase is the entry l of
the cross product `dφ × N`, so that the square sum over l is `|dφ|² - (dφ·N)² = |∇_Pφ|²`. For the
curvature the contraction `∑ₐ N_a R(e_α,e_β,e_a,T)` is up to the sign one entry of `R·ℓ`, since
`ℓ = T + σN` and `R(e_α,e_β,T,T) = 0`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Trilinear

open Angular (Space Sphere)
open Bel (ChartPoint)
open Connection (sign)
open DivCurl (arrayNorm)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (dι_e dι_pull entry_le_arrayNorm incl_over incl_slab pull setting)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Strategy.Provisional (PhasePair)
open WeylArray (epsilon)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- Lagrange's identity for the cross product with a unit vector. -/
theorem cross_square {u : Fin 3 → ℝ} (hu : ∑ a, u a ^ 2 = 1) (v : Fin 3 → ℝ) :
    ∑ l, (∑ a, u a * ∑ i, epsilon i a l * v i) ^ 2 =
      ∑ i, v i ^ 2 - (∑ i, u i * v i) ^ 2 := by
  rw [Fin.sum_univ_three] at hu
  have h₀ : ∑ a, u a * ∑ i, epsilon i a 0 * v i = u 2 * v 1 - u 1 * v 2 := by
    simp +decide [Fin.sum_univ_three,epsilon,barL,barR]
    ring
  have h₁ : ∑ a, u a * ∑ i, epsilon i a 1 * v i = u 0 * v 2 - u 2 * v 0 := by
    simp +decide [Fin.sum_univ_three,epsilon,barL,barR]
    ring
  have h₂ : ∑ a, u a * ∑ i, epsilon i a 2 * v i = u 1 * v 0 - u 0 * v 1 := by
    simp +decide [Fin.sum_univ_three,epsilon,barL,barR]
    ring
  rw [Fin.sum_univ_three,h₀,h₁,h₂,Fin.sum_univ_three,Fin.sum_univ_three]
  linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * hu

/-- The part of a vector orthogonal to a unit vector `σu`. -/
theorem projection_square {u : Fin 3 → ℝ} (hu : ∑ a, u a ^ 2 = 1) {s : ℝ} (hs : s * s = 1)
    (v : Fin 3 → ℝ) : ∑ i, (v i - s * u i * ∑ j, s * u j * v j) ^ 2 =
      ∑ i, v i ^ 2 - (∑ i, u i * v i) ^ 2 := by
  rw [Fin.sum_univ_three] at hu
  simp only [Fin.sum_univ_three]
  have h (j : Fin 3) : s * u j * (s * u 0 * v 0 + s * u 1 * v 1 + s * u 2 * v 2) =
      u j * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by
    linear_combination u j * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * hs
  rw [h,h,h]
  linear_combination (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 * hu

variable {S : ℝ} {B : Framed S}

/-- The multiplier `V_l^a = ∑ᵢ ε_{ial} eᵢφ` of the slope `e_a B_l`. -/
def crossEntry (B : Framed S) (f : ChartPoint → ℝ) (l a : Fin 3) (z : ChartPoint) : ℝ :=
  ∑ i, epsilon i a l * B.ds f i z

theorem crossEntry_continuous {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S))
    (l a : Fin 3) : ContinuousOn (crossEntry B f l a) (slab S) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (B.ds_smooth hf i).continuousOn

variable (Q : PhasePair B) (σ : Sign) (θ : Sphere)

/-- The unit normal of the sections in the labels. -/
theorem normal_labels (q : B.times × Space) :
    dι q ((Q.signed σ θ).null.N q) = (0,Q.N σ θ (incl q)) := by
  have h : B.T (incl q) + dι q ((Q.signed σ θ).null.N q) =
      B.T (incl q) + (0,Q.N σ θ (incl q)) :=
    ((congrArg (· + dι q ((Q.signed σ θ).null.N q)) (B.slabMetric.normal_eq q).symm).trans
      (map_add (dι q) _ _).symm).trans (Q.signed_L σ θ q)
  exact add_left_cancel h

/-- The square of the section gradient is `|dφ|² - (dφ·N)²`. -/
theorem angular_square (hm : B.Maximal) {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S))
    (q : B.times × Space) : (Q.signed σ θ).null.angularLength (f ∘ incl) q ^ 2 =
      ∑ i, B.ds f i (incl q) ^ 2 -
        (∑ i, Q.unitEntry σ θ i (incl q) * B.ds f i (incl q)) ^ 2 := by
  let C := setting hm
  let h := (Q.signed σ θ).null
  have hz : incl q ∈ slab S := incl_slab q
  have hs : σ.val * σ.val = 1 := Dispersive.Rays.TransportedDatum.sign_sq σ
  have hn (i : Fin 3) : B.field q (h.N q) (C.e i.succ q) =
      σ.val * Q.unitEntry σ θ i (incl q) := by
    refine (SlabMetric.field_apply _ _).trans ?_
    rw [normal_labels Q σ θ q,dι_e (hm := hm) q i.succ]
    exact (Q.unit_vector σ θ hz).2.2 i
  have hT : B.field q (C.e 0 q) (h.N q) = 0 := by
    rw [C.e_zero]
    exact h.N_perp q
  have hd (i : Fin 3) : C.d (f ∘ incl) q i = B.ds f i (incl q) :=
    Optical.Lapse.Framed.setting_ds q hf i
  have hD : mvfderiv A (f ∘ incl) q (h.N q) =
      ∑ i, σ.val * Q.unitEntry σ θ i (incl q) * B.ds f i (incl q) := by
    refine (ProductSlab.frame_apply C hT _).trans ?_
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (hn i) (hd i)
  have hsq := Recovery.screen_square C h (f ∘ incl) q
  simp only [hn,hd,hD] at hsq
  have h₀ : 0 ≤ B.field q (h.angular (f ∘ incl) q) (h.angular (f ∘ incl) q) :=
    hsq.symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (Real.sq_sqrt h₀).trans (hsq.trans ?_)
  exact projection_square (Q.unitEntry_square σ θ hm hz) hs _

/-- The contraction of the multiplier with the unit gradient is at most `|∇_Pφ|`. -/
theorem cross_le (hm : B.Maximal) {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S))
    (l : Fin 3) (q : B.times × Space) :
    |∑ a, Q.unitEntry σ θ a (incl q) * crossEntry B f l a (incl q)| ≤
      (Q.signed σ θ).null.angularLength (f ∘ incl) q := by
  have h := (angular_square Q σ θ hm hf q).trans
    (cross_square (Q.unitEntry_square σ θ hm (incl_slab q)) fun i => B.ds f i (incl q)).symm
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  exact (Finset.single_le_sum (f := fun l => (∑ a, Q.unitEntry σ θ a (incl q) *
    crossEntry B f l a (incl q)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)).trans_eq h.symm

/-- The contraction of `R(e_α,e_β,·,T)` with the unit gradient is at most `|R·ℓ|`. -/
theorem curvature_le (hv : B.Vacuum) (hm : B.Maximal) {z : ChartPoint} (hz : z ∈ slab S)
    (α β : Fin 4) : |∑ a : Fin 3, Q.unitEntry σ θ a z * B.R (α,β,a.succ,0) z| ≤
      arrayNorm (Q.RL σ θ z) := by
  let q := B.over z
  have hq : incl q = z := incl_over hz
  let C := setting hm
  have hW := B.frameCurvature_weyl hv hm hz
  have hs : σ.val * σ.val = 1 := Dispersive.Rays.TransportedDatum.sign_sq σ
  have hd (i : Fin 4) : dι q (C.e i q) = B.e i z := (dι_e (hm := hm) q i).trans (by rw [hq])
  have hN : ((0,Q.N σ θ z) : ChartPoint) =
      ∑ a : Fin 3, (σ.val * Q.unitEntry σ θ a z) • B.e a.succ z := by
    let N' : TangentSpace A q := pull q (0,Q.N σ θ z)
    have hN' : dι q N' = (0,Q.N σ θ z) := dι_pull q _
    have hg (i : Fin 4) : B.field q N' (C.e i q) = B.metric z (0,Q.N σ θ z) (B.e i z) := by
      refine (SlabMetric.field_apply _ _).trans ?_
      rw [hN',hd,hq]
      rfl
    have h₀ : B.metric z (0,Q.N σ θ z) (B.e 0 z) = 0 := by
      rw [B.metric_symm hz,B.e_zero hz]
      exact (Q.unit_vector σ θ hz).1
    have h := congrArg (dι q) (C.decompose q N')
    rw [hN',map_sum,Fin.sum_univ_succ] at h
    simp only [map_smul,hg,hd,h₀,mul_zero,zero_smul,map_zero,zero_add] at h
    refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [(Q.unit_vector σ θ hz).2.2 a,show sign a.succ = 1 from if_neg (Fin.succ_ne_zero a),
      one_mul]
  have he : Q.RL σ θ z (α,β,0) =
      -(σ.val * ∑ a : Fin 3, Q.unitEntry σ θ a z * B.R (α,β,a.succ,0) z) := by
    have hl (X Y : ChartPoint) : B.four z (B.e α z) (B.e β z) (B.e 0 z) (X + Y) =
        B.four z (B.e α z) (B.e β z) (B.e 0 z) X + B.four z (B.e α z) (B.e β z) (B.e 0 z) Y := by
      simp only [Optical.Lapse.Fields.four,map_add,add_apply]
    have hr (c : Fin 3 → ℝ) : B.four z (B.e α z) (B.e β z) (B.e 0 z)
        (∑ a, c a • B.e a.succ z) = ∑ a, c a * B.R (α,β,0,a.succ) z := by
      simp only [Optical.Lapse.Fields.four,Optical.Lapse.Fields.R,map_sum,map_smul,
        _root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    have hT : B.T z = B.e 0 z := (B.e_zero hz).symm
    have h₀ : B.four z (B.e α z) (B.e β z) (B.e 0 z) (B.e 0 z) = 0 := hW.second_diag α β 0
    change B.four z (B.e α z) (B.e β z) (B.e 0 z) (B.T z + (0,Q.N σ θ z)) = _
    rw [hl,hT,h₀,zero_add,hN,hr,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := hW.second α β 0 a.succ
    change B.R (α,β,0,a.succ) z = -B.R (α,β,a.succ,0) z at h
    rw [h]
    ring
  have h := entry_le_arrayNorm (Q.RL σ θ z) (α,β,0)
  rwa [he,abs_neg,abs_mul,Dispersive.Rays.TransportedDatum.sign_abs,one_mul] at h

end Curvature.LowReference.Trilinear
